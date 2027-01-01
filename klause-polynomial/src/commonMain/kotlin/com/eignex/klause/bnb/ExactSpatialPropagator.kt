package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.DEFAULT_EXACT_TERMS
import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactNonlinearTable
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.arithmetic.nonlinear.ExactRowActivity
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.ir.nonlinear.isTranscendental
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// Exact spatial propagation keeps a bound only when it moves by more than this share of its size
// (fixed-node MINLP/QFNRA A/B over 1e-6..1e-2, 2 seeds, tied verdicts and objectives); smaller moves are
// ignored without re-enqueuing, except when leaving zero or collapsing to a point or empty box.
private const val SPATIAL_MIN_EXACT_IMPROVEMENT: Double = 1e-4

internal fun SpatialColumnSpec.exactBox(): ExactBox = ExactBox(exactLower, exactUpper)

// Certified rational worklist FBBT over SpatialExpressionGraph linear rows and ExactNonlinearTable.
internal object ExactSpatialPropagator {
    private val BOOLEAN_BOX = ExactBox(BigFraction.ZERO, BigFraction.ONE)

    @Suppress("LongParameterList")
    fun propagate(
        graph: SpatialExpressionGraph,
        boxes: Array<ExactBox>,
        arithmetic: ExactRationalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
        pointOnlyTranscendentalOps: Boolean = false,
        stop: ExecutionControl = ExecutionControl.Never,
        tuning: BnbTuning = BnbTuning.DEFAULT,
    ): SpatialPropagationResult =
        ExactPropagation(graph, boxes, arithmetic, terms, pointOnlyTranscendentalOps, stop, tuning).run()

    // Certified rational propagation. An operator is dirty once another row or operator moved one of its columns.
    private class ExactPropagation(
        graph: SpatialExpressionGraph,
        boxes: Array<ExactBox>,
        private val arithmetic: ExactRationalArithmetic,
        private val terms: Int,
        private val pointOnlyTranscendentalOps: Boolean,
        stop: ExecutionControl,
        private val tuning: BnbTuning,
    ) : SpatialPropagation<ExactBox>(graph, boxes, tuning.spatialMaxExactPropagationSteps, stop) {
        private val opDirty = BooleanArray(graph.ops.size) { true }

        // The loaded row.
        private var coeffs = emptyArray<BigFraction>()
        private var activity = ExactRowActivity(0)

        override fun admit(col: Int, box: ExactBox): ExactBox = tightenDiscreteExact(graph.columns[col].kind, box)

        override fun isTightening(old: ExactBox, next: ExactBox): Boolean =
            isExactTightening(old, next, SPATIAL_MIN_EXACT_IMPROVEMENT)

        override fun takesOperator(opIdx: Int): Boolean = opDirty[opIdx].also { opDirty[opIdx] = false }

        override fun onMove(col: Int, opIdx: Int) {
            for (o in graph.opsByColumn[col]) if (o != opIdx) opDirty[o] = true
        }

        override fun loadRow(row: SpatialLinearRow): Boolean {
            val m = row.columns.size
            coeffs = Array(m) { row.exactCoeff(it) }
            activity = ExactRowActivity(m)
            for (k in 0 until m) {
                if (!coeffs[k].isZero) activity.add(k, boxes[row.columns[k]].scaledBy(coeffs[k]))
            }
            return activity.reaches(row.exactLower, row.exactUpper, row.strictLower, row.strictUpper)
        }

        override fun tightenTerm(row: SpatialLinearRow, k: Int): Boolean {
            val a = coeffs[k]
            if (a.isZero) return true
            val image = activity.remainder(k, row.exactLower, row.exactUpper)
            if (image.lower == null && image.upper == null) return true
            val col = row.columns[k]
            return moveTo(col, admit(col, boxes[col].intersect(image.scaledBy(a.reciprocal()))), NONE)
        }

        private fun skipsSeries(function: NonlinearOperator): Boolean =
            pointOnlyTranscendentalOps && function.isTranscendental()

        private fun roundOutward(box: ExactBox): ExactBox =
            roundExactBoxOutward(box, arithmetic, tuning.spatialExactBoundMaxBits, tuning.spatialExactRoundingBits)

        override fun coarsen(function: NonlinearOperator, image: ExactBox): ExactBox =
            if (skipsSeries(function)) image else roundOutward(image)

        override fun forward(op: SpatialOpNode, function: NonlinearOperator, args: List<ExactBox>): ExactBox? {
            if (skipsSeries(function) && !args.all { it.isPoint }) return exactStaticRange(function)
            val image = try {
                ExactNonlinearTable.forward(function, args, arithmetic, terms)
            } catch (_: ArithmeticResourceLimit) {
                return null
            }
            return roundOutward(image)
        }

        override fun backward(op: SpatialOpNode, function: NonlinearOperator, args: List<ExactBox>): List<ExactBox>? {
            if (skipsSeries(function)) return exactStaticArgDomain(function, args, boxes[op.result])
            return try {
                ExactNonlinearTable.backward(function, args, boxes[op.result], arithmetic, terms)
            } catch (_: ArithmeticResourceLimit) {
                args
            }
        }
    }

    private fun tightenDiscreteExact(kind: BnbColumnKind, box: ExactBox): ExactBox {
        if (box.isEmpty || kind == BnbColumnKind.REAL) return box
        val integers = box.integers()
        return if (kind == BnbColumnKind.BOOLEAN) integers.intersect(BOOLEAN_BOX) else integers
    }

    private fun isExactTightening(old: ExactBox, next: ExactBox, minExactImprovement: Double): Boolean {
        if (next.isEmpty || (!old.isPoint && next.isPoint)) return true
        val oldLo = old.lower
        val nextLo = next.lower
        val oldHi = old.upper
        val nextHi = next.upper
        val loImproved = (oldLo == null && nextLo != null) ||
            (oldLo != null && nextLo != null && nextLo > oldLo &&
                significantExactMove(oldLo, nextLo, minExactImprovement))
        val hiImproved = (oldHi == null && nextHi != null) ||
            (oldHi != null && nextHi != null && nextHi < oldHi &&
                significantExactMove(oldHi, nextHi, minExactImprovement))
        return loImproved || hiImproved
    }

    private fun significantExactMove(old: BigFraction, next: BigFraction, minExactImprovement: Double): Boolean {
        val oldD = old.toDouble()
        val nextD = next.toDouble()
        if (!oldD.isFinite() || !nextD.isFinite()) return true
        return abs(nextD - oldD) > minExactImprovement * maxOf(1.0, abs(oldD))
    }

    private fun roundExactBoxOutward(
        box: ExactBox,
        arithmetic: ExactRationalArithmetic,
        maxBoundBits: Int,
        roundingBits: Int,
    ): ExactBox {
        if (box.isEmpty || box.isPoint) return box
        val lo = box.lower?.let { roundOutwardIfWide(it, upper = false, arithmetic, maxBoundBits, roundingBits) }
        val hi = box.upper?.let { roundOutwardIfWide(it, upper = true, arithmetic, maxBoundBits, roundingBits) }
        return if (lo === box.lower && hi === box.upper) box else ExactBox(lo, hi)
    }

    private fun roundOutwardIfWide(
        value: BigFraction,
        upper: Boolean,
        arithmetic: ExactRationalArithmetic,
        maxBoundBits: Int,
        roundingBits: Int,
    ): BigFraction {
        if (value.maxBitLength() <= maxBoundBits) return value
        val scale = BigFraction.ofLong(1L shl roundingBits)
        val scaled = arithmetic.multiply(if (upper) value else value.negated(), scale)
        val ceiled = scaled.ceil()
        return arithmetic.divide(if (upper) ceiled else ceiled.negated(), scale)
    }

    private fun exactStaticRange(op: NonlinearOperator): ExactBox = when (op) {
        NonlinearOperator.Exp, is NonlinearOperator.ExpBase -> ExactBox.NONNEGATIVE
        NonlinearOperator.Sin, NonlinearOperator.Cos, NonlinearOperator.Tanh -> ExactBox.UNIT
        NonlinearOperator.Logistic -> ExactBox(BigFraction.ZERO, BigFraction.ONE)
        NonlinearOperator.Cosh -> ExactBox(BigFraction.ONE, null)
        else -> ExactBox.ENTIRE
    }

    private fun exactStaticArgDomain(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
    ): List<ExactBox>? = when (op) {
        NonlinearOperator.Exp, is NonlinearOperator.ExpBase -> {
            val upper = image.upper
            if (upper != null && upper.signum() <= 0) null else args
        }
        NonlinearOperator.Log, is NonlinearOperator.LogBase -> {
            val tightened = args[0].intersect(ExactBox.NONNEGATIVE)
            val upper = tightened.upper
            if (tightened.isEmpty || (upper != null && upper.signum() <= 0)) null
            else listOf(tightened)
        }
        NonlinearOperator.Asin, NonlinearOperator.Acos -> {
            val tightened = args[0].intersect(ExactBox.UNIT)
            if (tightened.isEmpty) null else listOf(tightened)
        }
        NonlinearOperator.Logistic -> {
            val lower = image.lower
            val upper = image.upper
            if ((upper != null && upper.signum() <= 0) ||
                (lower != null && lower >= BigFraction.ONE)
            ) null else args
        }
        else -> args
    }
}
