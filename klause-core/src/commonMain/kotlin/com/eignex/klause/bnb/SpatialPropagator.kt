package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.DEFAULT_EXACT_TERMS
import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactNonlinearTable
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.arithmetic.nonlinear.ExactRowActivity
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.OperandBox
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.divideUpper
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.ir.nonlinear.isTranscendental
import com.eignex.klause.solver.validation.DEFAULT_WORKING_FEASIBILITY_TOLERANCE
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

@InternalKlauseApi
sealed interface SpatialPropagationResult {
    @InternalKlauseApi
    data class Tightened(val changedColumns: IntArray, val usedCutoff: Boolean = false) : SpatialPropagationResult

    @InternalKlauseApi
    data class Conflict(val column: Int, val usedCutoff: Boolean = false) : SpatialPropagationResult
}

// The worklist over the columns of a graph, and the order in which it visits the rows and operators of each.
// A subclass holds the arithmetic of one box type.
@InternalKlauseApi
abstract class SpatialPropagation<B : OperandBox<B>>(
    protected val graph: SpatialExpressionGraph,
    protected val boxes: Array<B>,
    private val maxSteps: Int,
    protected val stop: ExecutionControl,
) {
    private val inQueue = BooleanArray(graph.numColumns)
    private val queue = IntArrayDeque(initialCapacity = graph.numColumns.coerceAtLeast(8))
    private val touched = BooleanArray(graph.numColumns)

    protected open val usedCutoff: Boolean get() = false
    protected open val isExhausted: Boolean get() = false

    // The part of a box that the kind of its column admits.
    protected abstract fun admit(col: Int, box: B): B

    // Whether a column moves when a step takes it from [old] to [next].
    protected abstract fun isTightening(old: B, next: B): Boolean

    // Sums a row over the current boxes, and returns false when nothing in them satisfies it.
    protected abstract fun loadRow(row: SpatialLinearRow): Boolean

    // Narrows the column of term [k] by the loaded row, and returns false when that leaves it no value.
    protected abstract fun tightenTerm(row: SpatialLinearRow, k: Int): Boolean

    // Null when the arithmetic reached its limit.
    protected abstract fun forward(op: SpatialOpNode, function: NonlinearOperator, args: List<B>): B?

    // Null when no argument reaches the result, and [args] itself when nothing follows for them.
    protected abstract fun backward(op: SpatialOpNode, function: NonlinearOperator, args: List<B>): List<B>?

    // An image of [backward] with ends that stay cheap to compute with.
    protected open fun coarsen(function: NonlinearOperator, image: B): B = image
    protected open fun functionOf(op: SpatialOpNode): NonlinearOperator = op.operator
    protected open fun takesOperator(opIdx: Int): Boolean = true
    protected open fun propagateConditionalRows(col: Int): Int = NONE
    protected open fun onVisit(col: Int) = Unit
    protected open fun onMove(col: Int, opIdx: Int) = Unit
    protected open fun holdsValue(col: Int, next: B): Boolean = !next.isEmpty

    protected open fun place(col: Int, next: B) {
        boxes[col] = next
        touched[col] = true
    }

    protected fun enqueue(col: Int) {
        if (!inQueue[col]) {
            inQueue[col] = true
            queue.addLast(col)
        }
    }

    fun run(): SpatialPropagationResult {
        for (col in 0 until graph.numColumns) {
            val next = admit(col, boxes[col])
            if (!holdsValue(col, next)) return SpatialPropagationResult.Conflict(col)
            if (next != boxes[col]) place(col, next)
            onVisit(col)
            enqueue(col)
        }
        var steps = 0
        while (queue.isNotEmpty() && steps < maxSteps && !stop() && !isExhausted) {
            val col = queue.removeFirst()
            inQueue[col] = false
            steps++
            onVisit(col)
            val conflict = propagateColumn(col)
            if (conflict != NONE) return SpatialPropagationResult.Conflict(conflict, usedCutoff)
        }
        val changed = IntArrayList()
        for (column in touched.indices) if (touched[column]) changed.add(column)
        return SpatialPropagationResult.Tightened(changed.toIntArray(), usedCutoff)
    }

    // The conflict column, or [NONE].
    @Suppress("ReturnCount")
    private fun propagateColumn(col: Int): Int {
        for (rowIdx in graph.rowsByColumn[col]) {
            if (stop()) break
            val conflict = propagateRow(graph.linearRows[rowIdx])
            if (conflict != NONE) return conflict
        }
        val conditional = propagateConditionalRows(col)
        if (conditional != NONE) return conditional
        for (opIdx in graph.opsByColumn[col]) {
            if (stop()) break
            if (!takesOperator(opIdx)) continue
            val conflict = propagateOperator(opIdx)
            if (conflict != NONE) return conflict
        }
        return NONE
    }

    protected fun propagateRow(row: SpatialLinearRow): Int {
        if (row.columns.isEmpty()) return NONE
        if (!loadRow(row)) return row.columns[0]
        for (k in row.columns.indices) if (!tightenTerm(row, k)) return row.columns[k]
        return NONE
    }

    @Suppress("ReturnCount")
    private fun propagateOperator(opIdx: Int): Int {
        val op = graph.ops[opIdx]
        val function = functionOf(op)
        val args = List(op.arguments.size) { boxes[op.arguments[it]] }
        val image = forward(op, function, args) ?: return NONE
        if (!narrow(op.result, image, opIdx)) return op.result
        val images = backward(op, function, args)
        if (images == null) return op.arguments.firstOrNull() ?: op.result
        if (images === args) return NONE
        for (k in op.arguments.indices) {
            if (!narrow(op.arguments[k], coarsen(function, images[k]), opIdx)) return op.arguments[k]
        }
        return NONE
    }

    // Narrows a column to its values in [image], and returns false when there are none.
    private fun narrow(col: Int, image: B, opIdx: Int): Boolean =
        moveTo(col, admit(col, boxes[col].intersect(image)), opIdx)

    protected fun moveTo(col: Int, next: B, opIdx: Int): Boolean {
        if (!holdsValue(col, next)) return false
        if (isTightening(boxes[col], next)) {
            place(col, next)
            onMove(col, opIdx)
            enqueue(col)
        }
        return true
    }

    @InternalKlauseApi
    companion object {
        // Stands for a row in place of an operator index, and for no conflict in place of a column.
        const val NONE = -1
    }
}

// Outward binary64 and certified rational worklist FBBT over SpatialExpressionGraph linear rows and nonlinear tables.
@InternalKlauseApi
object SpatialPropagator {
    private val BOOLEAN_EXACT_BOX = ExactBox(BigFraction.ZERO, BigFraction.ONE)

    fun propagateNumerical(
        graph: SpatialExpressionGraph,
        boxes: Array<RealBox>,
        integralityTol: Double = 10.0 * DEFAULT_WORKING_FEASIBILITY_TOLERANCE,
        activeGuardedRows: List<SpatialLinearRow> = emptyList(),
        operatorAbsTol: Double = 0.0,
        operatorRelTol: Double = 0.0,
        objectiveCutoff: Double = Double.POSITIVE_INFINITY,
        cutoffMargin: Double = 0.0,
        stop: ExecutionControl = ExecutionControl.Never,
        tuning: BnbTuning = BnbTuning.DEFAULT,
    ): SpatialPropagationResult = NumericalPropagation(
        graph,
        boxes,
        integralityTol,
        activeGuardedRows,
        operatorAbsTol,
        operatorRelTol,
        buildObjectiveCutoffRow(graph, objectiveCutoff, cutoffMargin),
        stop,
        tuning,
    ).run()

    @Suppress("LongParameterList")
    fun propagateExact(
        graph: SpatialExpressionGraph,
        boxes: Array<ExactBox>,
        arithmetic: ExactRationalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
        pointOnlyTranscendentalOps: Boolean = false,
        stop: ExecutionControl = ExecutionControl.Never,
        tuning: BnbTuning = BnbTuning.DEFAULT,
    ): SpatialPropagationResult =
        ExactPropagation(graph, boxes, arithmetic, terms, pointOnlyTranscendentalOps, stop, tuning).run()

    // Outward binary64 propagation under the source tolerances, with the rows that only some nodes have.
    @Suppress("LongParameterList")
    private class NumericalPropagation(
        graph: SpatialExpressionGraph,
        boxes: Array<RealBox>,
        private val integralityTol: Double,
        activeGuardedRows: List<SpatialLinearRow>,
        private val operatorAbsTol: Double,
        private val operatorRelTol: Double,
        private val cutoffRow: SpatialLinearRow?,
        stop: ExecutionControl,
        tuning: BnbTuning,
    ) : SpatialPropagation<RealBox>(graph, boxes, tuning.spatialMaxPropagationSteps, stop) {
        private val strictLower = BooleanArray(graph.numColumns) { graph.columns[it].strictLower }
        private val strictUpper = BooleanArray(graph.numColumns) { graph.columns[it].strictUpper }
        private val liveGuarded = ArrayList<SpatialLinearRow>(activeGuardedRows)
        private val guardedActivated = BooleanArray(graph.guardedRows.size)
        private val inCutoffRow = cutoffRow?.let { row ->
            BooleanArray(graph.numColumns).also { mask -> for (c in row.columns) mask[c] = true }
        }
        private var onCutoffRow = false
        private var cutoffSteps = 0
        private val cutoffStepLimit =
            minOf(tuning.spatialMaxPropagationSteps, maxOf(tuning.spatialCutoffFbbtMaxSteps, 2 * graph.numColumns))
        private val minImprovement = tuning.spatialMinImprovement
        private val cutoffMinImprovement = maxOf(minImprovement, SPATIAL_CUTOFF_FBBT_MIN_IMPROVEMENT)
        override var usedCutoff = false
            private set
        override val isExhausted: Boolean get() = usedCutoff && cutoffSteps >= cutoffStepLimit

        // The loaded row.
        private var totalLo = 0.0
        private var totalHi = 0.0
        private var infLoCount = 0
        private var infHiCount = 0
        private var termLo = DoubleArray(0)
        private var termHi = DoubleArray(0)
        private var coefficients = emptyArray<RealBox>()
        private var effLower = 0.0
        private var effUpper = 0.0

        override fun admit(col: Int, box: RealBox): RealBox =
            tightenDiscreteNumerical(graph.columns[col].kind, box, integralityTol)

        override fun isTightening(old: RealBox, next: RealBox): Boolean =
            isMeaningfulTightening(old, next, if (usedCutoff || onCutoffRow) cutoffMinImprovement else minImprovement)

        // A side is strict until it moves.
        private fun keepsStrictLower(col: Int, next: RealBox): Boolean =
            strictLower[col] && next.lower <= boxes[col].lower

        private fun keepsStrictUpper(col: Int, next: RealBox): Boolean =
            strictUpper[col] && next.upper >= boxes[col].upper

        override fun holdsValue(col: Int, next: RealBox): Boolean =
            !next.isEmpty && !(next.isPoint && (keepsStrictLower(col, next) || keepsStrictUpper(col, next)))

        override fun place(col: Int, next: RealBox) {
            strictLower[col] = keepsStrictLower(col, next)
            strictUpper[col] = keepsStrictUpper(col, next)
            super.place(col, next)
        }

        override fun onVisit(col: Int) {
            if (usedCutoff) cutoffSteps++
            activateGuardedFor(col)
        }

        override fun onMove(col: Int, opIdx: Int) {
            if (opIdx != NONE) activateGuardedFor(col) else if (onCutoffRow) usedCutoff = true
        }

        private fun activateGuardedFor(col: Int) {
            for (gIdx in graph.guardedRows.indices) {
                if (guardedActivated[gIdx]) continue
                val g = graph.guardedRows[gIdx]
                if (g.activatorColumn != col || !g.activeIn(boxes[col])) continue
                guardedActivated[gIdx] = true
                liveGuarded.add(g.row)
                for (rc in g.row.columns) enqueue(rc)
            }
        }

        @Suppress("ReturnCount")
        override fun propagateConditionalRows(col: Int): Int {
            for (row in liveGuarded) {
                if (stop()) break
                if (col in row.columns) propagateRow(row).let { if (it != NONE) return it }
            }
            if (cutoffRow == null || inCutoffRow?.get(col) != true || cutoffSteps >= cutoffStepLimit || stop()) {
                return NONE
            }
            onCutoffRow = true
            val conflict = propagateRow(cutoffRow)
            onCutoffRow = false
            if (conflict != NONE) usedCutoff = true
            return conflict
        }

        @Suppress("CyclomaticComplexMethod")
        override fun loadRow(row: SpatialLinearRow): Boolean {
            val m = row.columns.size
            if (termLo.size < m) {
                termLo = DoubleArray(m)
                termHi = DoubleArray(m)
                coefficients = Array(m) { RealBox.ZERO }
            }
            totalLo = 0.0
            totalHi = 0.0
            infLoCount = 0
            infHiCount = 0
            var maxMag = 0.0
            var magFinite = true
            val trackMagnitude = row.readsSlack && row.rowRelTol > 0.0
            for (k in 0 until m) {
                val coeffBox = row.coeffBox(k)
                coefficients[k] = coeffBox
                if (coeffBox.isZero) continue
                val term = coeffBox.timesOutward(boxes[row.columns[k]])
                termLo[k] = term.lower
                termHi[k] = term.upper
                if (term.lower.isFinite()) totalLo = outwardAddLower(totalLo, term.lower) else infLoCount++
                if (term.upper.isFinite()) totalHi = outwardAddUpper(totalHi, term.upper) else infHiCount++
                if (trackMagnitude && magFinite) {
                    if (term.lower.isFinite() && term.upper.isFinite()) {
                        maxMag = outwardAddUpper(maxMag, maxOf(abs(term.lower), abs(term.upper)))
                    } else {
                        magFinite = false
                    }
                }
            }
            val effAbs = row.effectiveRowAbsTol(boxes)
            effLower = row.relaxedLower(effAbs, maxMag, magFinite)
            effUpper = row.relaxedUpper(effAbs, maxMag, magFinite)
            val belowLower = infHiCount == 0 && effLower.isFinite() &&
                (totalHi < effLower || (row.strictLower && totalHi == effLower))
            val aboveUpper = infLoCount == 0 && effUpper.isFinite() &&
                (totalLo > effUpper || (row.strictUpper && totalLo == effUpper))
            return !belowLower && !aboveUpper
        }

        @Suppress("CyclomaticComplexMethod", "ReturnCount")
        override fun tightenTerm(row: SpatialLinearRow, k: Int): Boolean {
            val coeffBox = coefficients[k]
            if (coeffBox.isZero) return true
            val restLo = when {
                infLoCount == 0 -> outwardAddLower(totalLo, -termLo[k])
                infLoCount == 1 && !termLo[k].isFinite() -> totalLo
                else -> Double.NEGATIVE_INFINITY
            }
            val restHi = when {
                infHiCount == 0 -> outwardAddUpper(totalHi, -termHi[k])
                infHiCount == 1 && !termHi[k].isFinite() -> totalHi
                else -> Double.POSITIVE_INFINITY
            }
            val rhsLo = outwardAddLower(effLower, -restHi)
            val rhsHi = outwardAddUpper(effUpper, -restLo)
            if (!rhsLo.isFinite() && !rhsHi.isFinite()) return true
            val col = row.columns[k]
            val implied = numericalQuotientBox(RealBox(rhsLo, rhsHi), coeffBox)
            val next = admit(col, boxes[col].intersect(implied))
            // A strict row over one column makes the side it moves strict.
            val single = row.columns.size == 1
            val rising = coeffBox.lower > 0.0
            val falling = coeffBox.upper < 0.0
            val strictLo = single && ((rising && row.strictLower) || (falling && row.strictUpper)) &&
                implied.lower.isFinite() && next.lower == implied.lower
            val strictHi = single && ((rising && row.strictUpper) || (falling && row.strictLower)) &&
                implied.upper.isFinite() && next.upper == implied.upper
            if (((strictLo || strictHi) && next.isPoint) || !moveTo(col, next, NONE)) return false
            if (strictLo && next.lower <= boxes[col].lower) sharpen(strictLower, col)
            if (strictHi && next.upper >= boxes[col].upper) sharpen(strictUpper, col)
            return true
        }

        private fun sharpen(strict: BooleanArray, col: Int) {
            if (strict[col]) return
            strict[col] = true
            enqueue(col)
        }

        override fun functionOf(op: SpatialOpNode): NonlinearOperator =
            refineStrictOperator(op, boxes, strictLower, strictUpper)

        private fun relaxed(op: SpatialOpNode, image: RealBox): RealBox =
            if (op.readsSlack) relaxImageBox(image, op.effectiveOperatorAbsTol(boxes, operatorAbsTol), operatorRelTol)
            else image

        override fun forward(op: SpatialOpNode, function: NonlinearOperator, args: List<RealBox>): RealBox =
            relaxed(op, NonlinearFunctionTable.forwardNumerical(function, args) { stop.charge(1L) })

        override fun backward(op: SpatialOpNode, function: NonlinearOperator, args: List<RealBox>): List<RealBox>? {
            val images = NonlinearFunctionTable.backwardNumerical(
                function, args, relaxed(op, boxes[op.result]),
            ) { stop.charge(1L) } ?: return null
            return if (op.isQuotientProduct) refineQuotientBackward(op, images) else images
        }

        @Suppress("ReturnCount")
        private fun refineQuotientBackward(op: SpatialOpNode, images: List<RealBox>): List<RealBox>? {
            val divArg = op.quotientDivisorArg
            val divBox = images[divArg]
            val minDivMag = if (divBox.containsZero) 0.0 else minOf(abs(divBox.lower), abs(divBox.upper))
            if (!(minDivMag > 0.0)) return images
            val rawQuot = numericalQuotientBox(boxes[op.result], divBox)
            val quotImage = if (op.readsSlack) {
                val absTol = if (operatorAbsTol > 0.0 &&
                    minDivMag > 1.0) divideUpper(operatorAbsTol, minDivMag) else operatorAbsTol
                relaxImageBox(rawQuot, absTol, operatorRelTol)
            } else rawQuot
            val quotArg = 1 - divArg
            val narrowed = images[quotArg].intersect(quotImage)
            if (narrowed.isEmpty) return null
            return if (narrowed ==
                images[quotArg]) images else List(images.size) { if (it == quotArg) narrowed else images[it] }
        }
    }

    private fun buildObjectiveCutoffRow(
        graph: SpatialExpressionGraph,
        objectiveCutoff: Double,
        cutoffMargin: Double,
    ): SpatialLinearRow? {
        val obj = graph.objective ?: return null
        if (!objectiveCutoff.isFinite() || !cutoffMargin.isFinite() || cutoffMargin < 0.0) return null
        val cols = IntArrayList()
        val coeffs = ArrayList<Double>()
        val exactList = obj.exactCoefficients?.let { ArrayList<BigFraction>() }
        for (c in obj.coefficients.indices) {
            val exactC = obj.exactCoefficients?.get(c)
            val d = obj.coefficients[c]
            if (d == 0.0 && exactC?.isZero != false) continue
            cols.add(c)
            coeffs.add(d)
            if (exactList != null && exactC != null) exactList.add(exactC)
        }
        if (cols.isEmpty()) return null
        val constLo = obj.exactConstant.toOutwardLowerDouble()
        if (!constLo.isFinite()) return null
        val paddedUpper = outwardAddUpper(outwardAddUpper(objectiveCutoff, -constLo), cutoffMargin)
        if (!paddedUpper.isFinite()) return null
        return SpatialLinearRow(
            cols.toIntArray(), DoubleArray(coeffs.size) { coeffs[it] }, exactList,
            lower = Double.NEGATIVE_INFINITY, upper = paddedUpper, exactLower = null, exactUpper = null,
            readsSlack = false,
        )
    }

    private fun refineStrictOperator(
        op: SpatialOpNode,
        boxes: Array<RealBox>,
        strictLower: BooleanArray,
        strictUpper: BooleanArray,
    ): NonlinearOperator {
        val atan2 = op.operator as? NonlinearOperator.Atan2 ?: return op.operator
        fun excludesZero(c: Int) =
            (boxes[c].lower == 0.0 && strictLower[c]) || (boxes[c].upper == 0.0 && strictUpper[c])
        val ordEx = excludesZero(op.arguments[0])
        val absEx = excludesZero(op.arguments[1])
        return if (!ordEx && !absEx) atan2
        else atan2.copy(
            ordinateIncludesZero = atan2.ordinateIncludesZero && !ordEx,
            abscissaIncludesZero = atan2.abscissaIncludesZero && !absEx,
        )
    }

    private fun SpatialLinearRow.isRelaxed(effAbs: Double): Boolean = readsSlack && (effAbs > 0.0 || rowRelTol > 0.0)

    // A relative tolerance over an unbounded activity leaves only a single term to relax against.
    private fun SpatialLinearRow.slackIsUnbounded(magFinite: Boolean): Boolean =
        rowRelTol >= 1.0 || (rowRelTol > 0.0 && !magFinite && columns.size != 1)

    private fun SpatialLinearRow.relaxedLower(effAbs: Double, maxMag: Double, magFinite: Boolean): Double = when {
        !isRelaxed(effAbs) || strictLower -> lower
        slackIsUnbounded(magFinite) -> Double.NEGATIVE_INFINITY
        !lower.isFinite() -> lower
        rowRelTol > 0.0 && !magFinite -> singleTermRelaxedLowerDouble(lower, effAbs, rowRelTol)
        else -> outwardAddLower(lower, -slackAt(effAbs, lower, maxMag))
    }

    private fun SpatialLinearRow.relaxedUpper(effAbs: Double, maxMag: Double, magFinite: Boolean): Double = when {
        !isRelaxed(effAbs) || strictUpper -> upper
        slackIsUnbounded(magFinite) -> Double.POSITIVE_INFINITY
        !upper.isFinite() -> upper
        rowRelTol > 0.0 && !magFinite -> -singleTermRelaxedLowerDouble(-upper, effAbs, rowRelTol)
        else -> outwardAddUpper(upper, slackAt(effAbs, upper, maxMag))
    }

    private fun SpatialLinearRow.slackAt(effAbs: Double, bound: Double, maxMag: Double): Double =
        maxOf(effAbs, if (rowRelTol > 0.0) (rowRelTol * maxOf(abs(bound), maxMag)).nextUp() else 0.0)

    private fun singleTermRelaxedLowerDouble(lo: Double, absTol: Double, relTol: Double): Double {
        val byAbs = outwardAddLower(lo, -absTol)
        val byRelBound = outwardAddLower(lo, -(relTol * abs(lo)).nextUp())
        val denom = if (lo >= 0.0) (1.0 + relTol).nextUp() else (1.0 - relTol).nextDown()
        return minOf(byAbs, byRelBound, (lo / denom).nextDown())
    }

    private fun relaxImageBox(box: RealBox, absTol: Double, relTol: Double): RealBox {
        if (box.isEmpty || (absTol <= 0.0 && relTol <= 0.0)) return box
        if (relTol >= 1.0) return RealBox.ENTIRE
        val effRel = if (relTol > 0.0) ((2.0 * relTol) / (1.0 - relTol)).nextUp() else 0.0
        val lo = if (box.lower.isFinite()) {
            outwardAddLower(box.lower, -maxOf(absTol, (effRel * abs(box.lower)).nextUp()))
        } else Double.NEGATIVE_INFINITY
        val hi = if (box.upper.isFinite()) {
            outwardAddUpper(box.upper, maxOf(absTol, (effRel * abs(box.upper)).nextUp()))
        } else Double.POSITIVE_INFINITY
        return RealBox(lo, hi)
    }

    private fun tightenDiscreteNumerical(kind: BnbColumnKind, box: RealBox, tol: Double): RealBox {
        if (box.isEmpty || kind == BnbColumnKind.REAL) return box
        var lo = if (box.lower.isFinite()) ceil(box.lower - tol) else box.lower
        var hi = if (box.upper.isFinite()) floor(box.upper + tol) else box.upper
        if (kind == BnbColumnKind.BOOLEAN) {
            lo = maxOf(lo, 0.0)
            hi = minOf(hi, 1.0)
        }
        return RealBox(lo, hi)
    }

    // A bound that leaves zero counts at any size: an operand kept off zero bounds what it divides, and a large operand
    // can turn the smallest one into a conflict. Each side leaves zero once, so this adds no slow convergence.
    private fun isMeaningfulTightening(old: RealBox, next: RealBox, minImprovement: Double): Boolean =
        (old.lower <= 0.0 && next.lower > 0.0) || (old.upper >= 0.0 && next.upper < 0.0) ||
            next.isEmpty || (!old.isPoint && next.isPoint) ||
            (!old.lower.isFinite() && next.lower.isFinite()) ||
            (next.lower > old.lower && (next.lower - old.lower) > minImprovement * maxOf(1.0, abs(old.lower))) ||
            (!old.upper.isFinite() && next.upper.isFinite()) ||
            (next.upper < old.upper && (old.upper - next.upper) > minImprovement * maxOf(1.0, abs(old.upper)))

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
        private var coeffs = emptyArray<BigFraction>()
        private var activity = ExactRowActivity(0)

        override fun admit(col: Int, box: ExactBox): ExactBox = when {
            box.isEmpty || graph.columns[col].kind == BnbColumnKind.REAL -> box
            graph.columns[col].kind == BnbColumnKind.BOOLEAN -> box.integers().intersect(BOOLEAN_EXACT_BOX)
            else -> box.integers()
        }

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
            for (k in 0 until m) if (!coeffs[k].isZero) activity.add(k, boxes[row.columns[k]].scaledBy(coeffs[k]))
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

        private fun roundOutward(box: ExactBox): ExactBox {
            if (box.isEmpty || box.isPoint) return box
            val maxBits = tuning.spatialExactBoundMaxBits
            val roundBits = tuning.spatialExactRoundingBits
            val lo = box.lower?.let { roundExactDyadic(it, false, arithmetic, maxBits, roundBits) }
            val hi = box.upper?.let { roundExactDyadic(it, true, arithmetic, maxBits, roundBits) }
            return if (lo === box.lower && hi === box.upper) box else ExactBox(lo, hi)
        }

        override fun coarsen(function: NonlinearOperator, image: ExactBox): ExactBox =
            if (skipsSeries(function)) image else roundOutward(image)

        override fun forward(op: SpatialOpNode, function: NonlinearOperator, args: List<ExactBox>): ExactBox? {
            if (skipsSeries(function) && !args.all { it.isPoint }) return exactStaticRange(function)
            return try {
                roundOutward(ExactNonlinearTable.forward(function, args, arithmetic, terms))
            } catch (_: ArithmeticResourceLimit) {
                null
            }
        }

        override fun backward(op: SpatialOpNode, function: NonlinearOperator, args: List<ExactBox>): List<ExactBox>? =
            if (skipsSeries(function)) exactStaticArgDomain(function, args, boxes[op.result])
            else try {
                ExactNonlinearTable.backward(function, args, boxes[op.result], arithmetic, terms)
            } catch (_: ArithmeticResourceLimit) {
                args
            }
    }

    private fun isExactTightening(old: ExactBox, next: ExactBox, minImp: Double): Boolean {
        if (next.isEmpty || (!old.isPoint && next.isPoint)) return true
        fun moved(o: BigFraction?, n: BigFraction?, upper: Boolean): Boolean {
            if (n == null) return false
            if (o == null) return true
            if (if (upper) n >= o else n <= o) return false
            val oD = o.toDouble()
            val nD = n.toDouble()
            return !oD.isFinite() || !nD.isFinite() || abs(nD - oD) > minImp * maxOf(1.0, abs(oD))
        }
        return moved(old.lower, next.lower, false) || moved(old.upper, next.upper, true)
    }

    private fun exactStaticRange(op: NonlinearOperator): ExactBox = when (op) {
        NonlinearOperator.Exp, is NonlinearOperator.ExpBase -> ExactBox.NONNEGATIVE
        NonlinearOperator.Sin, NonlinearOperator.Cos, NonlinearOperator.Tanh -> ExactBox.UNIT
        NonlinearOperator.Logistic -> BOOLEAN_EXACT_BOX
        NonlinearOperator.Cosh -> ExactBox(BigFraction.ONE, null)
        else -> ExactBox.ENTIRE
    }

    private fun exactStaticArgDomain(op: NonlinearOperator, args: List<ExactBox>, image: ExactBox): List<ExactBox>? =
        when (op) {
            NonlinearOperator.Exp, is NonlinearOperator.ExpBase ->
                if (image.upper != null && image.upper.signum() <= 0) null else args
            NonlinearOperator.Log, is NonlinearOperator.LogBase -> args[0].intersect(ExactBox.NONNEGATIVE).let { t ->
                if (t.isEmpty || (t.upper != null && t.upper.signum() <= 0)) null else listOf(t)
            }
            NonlinearOperator.Asin, NonlinearOperator.Acos ->
                args[0].intersect(ExactBox.UNIT).let { t -> if (t.isEmpty) null else listOf(t) }
            NonlinearOperator.Logistic ->
                if ((image.upper != null && image.upper.signum() <= 0) ||
                    (image.lower != null && image.lower >= BigFraction.ONE)
                ) null else args
            else -> args
        }
}

// Rounds a wide exact rational outward (or downward when `upper = false`) onto a `2^-roundingBits` grid.
@InternalKlauseApi
fun roundExactDyadic(
    value: BigFraction,
    upper: Boolean,
    arithmetic: ExactRationalArithmetic,
    maxBits: Int,
    roundingBits: Int,
): BigFraction {
    if (value.maxBitLength() <= maxBits) return value
    val scale = BigFraction.ofLong(1L shl roundingBits)
    val ceiled = arithmetic.multiply(if (upper) value else value.negated(), scale).ceil()
    return arithmetic.divide(if (upper) ceiled else ceiled.negated(), scale)
}
