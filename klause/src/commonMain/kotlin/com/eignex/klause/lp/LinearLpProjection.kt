package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.floorBigInt
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toDouble
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class LinearLpProjection {
    private val wideRoundings = HashMap<LinearRow, WideRoundingResult>()

    internal val cachedWideRoundingCount: Int get() = wideRoundings.size

    private fun wideRounding(row: LinearRow): WideRounding? =
        wideRoundings.getOrPut(row) { WideRoundingResult(computeWideRounding(row)) }.rounding

    internal fun emitWide(row: LinearRow, builder: RelaxationBuilder) {
        if (row.relation != LinearOp.LE && row.relation != LinearOp.EQ) return
        row.emitWideOuterRows(builder, wideRounding(row))
    }
}

internal fun Linear.emitLpRelaxation(
    builder: RelaxationBuilder,
    projection: LinearLpProjection? = null,
) {
    if (isImplied) {
        val lit = activatorLit
        val pinned = builder.liveBool(Lit.variable(lit))
        if (pinned != null) {
            if (pinned != Lit.isPositive(lit)) return
            if (isRange && builder is ExactRelaxationBuilder && tryEmitLinearRange(builder, lit)) return
            val form = guardedForm ?: return
            for (row in form.rows) row.emitImpliedLpRelaxation(builder, lit)
            return
        }
        if (builder is ExactRelaxationBuilder && builder.assertedRowsOnly) return
        if (isIntegerOnly && !hasRealStorage) {
            val form = guardedForm ?: return
            for (row in form.rows) row.emitImpliedIntegerLpRelaxation(builder, lit)
        }
        return
    }
    if (isRange && builder is ExactRelaxationBuilder && tryEmitLinearRange(builder)) return
    for (row in linearRows) row.emitLpRelaxation(builder, projection)
}

private fun Linear.tryEmitLinearRange(
    builder: ExactRelaxationBuilder,
    activatorLit: Int = Lit.NONE,
): Boolean = when (val s = storage) {
    is LinearStorage.Float64 -> {
        val iv = s.intervalOrNull ?: return false
        val lower = iv.lower ?: return false
        val upper = iv.upper ?: return false
        if (activatorLit != Lit.NONE || lower >= upper || iv.lowerStrict || iv.upperStrict ||
            boolLits.isNotEmpty() || vars.isNotEmpty()
        ) {
            return false
        }
        val variables = s.realCoefficients.sourceVariables(realVars)
        val columns = IntArray(variables.size) { builder.realColumn(variables[it]) }
        if (columns.any { it < 0 }) return false
        builder.realRange(columns, s.realCoefficients.sourceCoefficients(), lower, upper)
        true
    }

    is LinearStorage.Int64 -> {
        val iv = s.accepted as? LinearRowSet.Interval<Long> ?: return false
        val lower = iv.lower ?: return false
        val upper = iv.upper ?: return false
        if (lower >= upper || iv.lowerStrict || iv.upperStrict || boolLits.any { !Lit.isPositive(it) }) return false
        val columns = IntArray(size) { index ->
            val reference = ref(index)
            when {
                Term.isBool(reference) -> builder.boolColumn(Lit.variable(Term.lit(reference)))
                Term.isInt(reference) -> builder.intColumn(Term.intVar(reference))
                else -> builder.realColumn(Term.realVar(reference)).also { if (it < 0) return false }
            }
        }
        val rows = (linearForm ?: checkNotNull(guardedForm)).rows
        if (rows.all { it.compactRelaxationSupported() }) {
            builder.integerRange(columns, s.coefficients.toLongArray(), lower, upper, activatorLit)
        } else {
            val range = numericalRangeOf(s.toBigInterval()) ?: return false
            builder.exactRange(columns, range, activatorLit)
        }
    }

    is LinearStorage.Wide -> {
        val iv = s.intervalOrNull ?: return false
        val lower = iv.lower ?: return false
        val upper = iv.upper ?: return false
        if (lower >= upper || iv.lowerStrict || iv.upperStrict || boolLits.any { !Lit.isPositive(it) }) return false
        val columns = IntArray(size) { index ->
            val reference = ref(index)
            when {
                Term.isBool(reference) -> builder.boolColumn(Lit.variable(Term.lit(reference)))
                Term.isInt(reference) -> builder.intColumn(Term.intVar(reference))
                else -> builder.realColumn(Term.realVar(reference)).also { if (it < 0) return false }
            }
        }
        val range = numericalRangeOf(iv) ?: return false
        builder.exactRange(columns, range, activatorLit)
    }
}

private fun Linear.numericalRangeOf(iv: LinearRowSet.Interval<BigInt>): NumericalLinearRange? {
    val lower = iv.lower ?: return null
    val upper = iv.upper ?: return null
    val coeffs = storage.primaryConstants as? com.eignex.klause.ir.IntegralConstants ?: return null
    var scale = BIG_ONE
    for (b in listOf(lower, upper)) {
        val m = b.abs()
        if (m > scale) scale = m
    }
    for (index in 0 until size) {
        val m = coeffs.exactCoeff(index).abs()
        if (m > scale) scale = m
    }
    val scaledLower = BigFraction.of(lower, scale)
    val scaledUpper = BigFraction.of(upper, scale)
    if (!scaledLower.projectsToDouble() || !scaledUpper.projectsToDouble() ||
        !(scaledUpper - scaledLower).projectsToDouble()
    ) return null
    val scaled = List(size) { BigFraction.of(coeffs.exactCoeff(it), scale) }
    if (scaled.any { !it.projectsToDouble() }) return null
    return NumericalLinearRange(scaled, scaledLower, scaledUpper)
}

internal fun LinearRow.emitWideLpRelaxation(builder: RelaxationBuilder) =
    emitWideOuterRows(builder, computeWideRounding(this))

private fun LinearRow.emitWideOuterRows(builder: RelaxationBuilder, rounded: WideRounding?) {
    val variables = intVars
    rounded ?: return
    val split = splitColumns(builder) ?: return
    for (i in variables.indices) {
        if (!split.straddles(i)) continue
        val cp = builder.auxColumn(0L, split.plusUpper(i))
        val cm = builder.auxColumn(0L, split.minusUpper(i))
        builder.realRow(
            intArrayOf(builder.intColumn(variables[i]), cp, cm),
            doubleArrayOf(1.0, -1.0, 1.0),
            LinearOp.EQ,
            0.0,
            strict = false,
        )
        split.seat(i, cp, cm)
    }
    emitWideOuterRow(builder, rounded, ge = false, split)
    if (relation == LinearOp.EQ) emitWideOuterRow(builder, rounded, ge = true, split)
}

// A coefficient rounds outward on the side of zero its column sits, so a column the model leaves open on
// that side has no direction. Splitting it over its root box would cap it at an unstated endpoint, so the
// row is declined (null).
private fun LinearRow.splitColumns(builder: RelaxationBuilder): WideSplit? {
    val variables = intVars
    val nonNegative = BooleanArray(variables.size)
    val straddling = BooleanArray(variables.size)
    val plusUpper = LongArray(variables.size)
    val minusUpper = LongArray(variables.size)
    for (i in variables.indices) {
        val v = variables[i]
        if (!builder.statesLowerBound(v) && !builder.statesUpperBound(v)) return null
        val dom = builder.rootDomain(v)
        nonNegative[i] = builder.statesLowerBound(v) && dom.min >= 0L
        if (nonNegative[i] || (builder.statesUpperBound(v) && dom.max <= 0L)) continue
        if (!builder.statesBothBounds(v)) return null
        if (dom.min == Long.MIN_VALUE) return null // the negative part's upper bound would overflow
        straddling[i] = true
        plusUpper[i] = dom.max
        minusUpper[i] = -dom.min
    }
    return WideSplit(nonNegative, straddling, plusUpper, minusUpper)
}

// A straddling column is split as `x = x⁺ − x⁻`; the part handles exist only after `seat`.
private class WideSplit(
    private val nonNegative: BooleanArray,
    private val straddling: BooleanArray,
    private val plusUpper: LongArray,
    private val minusUpper: LongArray,
) {
    private val plusCol = IntArray(nonNegative.size) { -1 }
    private val minusCol = IntArray(nonNegative.size) { -1 }

    fun straddles(i: Int): Boolean = straddling[i]

    fun plusUpper(i: Int): Long = plusUpper[i]

    fun minusUpper(i: Int): Long = minusUpper[i]

    fun seat(i: Int, plus: Int, minus: Int) {
        plusCol[i] = plus
        minusCol[i] = minus
    }

    fun plus(i: Int): Int = plusCol[i]

    fun minus(i: Int): Int = minusCol[i]

    fun roundsDown(i: Int, ge: Boolean): Boolean = nonNegative[i] != ge
}

private fun LinearRow.emitWideOuterRow(
    builder: RelaxationBuilder,
    rounded: WideRounding,
    ge: Boolean,
    split: WideSplit,
) {
    val variables = intVars
    var straddle = 0
    for (i in variables.indices) if (split.straddles(i)) straddle++
    val cols = IntArray(variables.size + straddle)
    val dcoeffs = DoubleArray(cols.size)
    var w = 0
    for (i in variables.indices) {
        if (split.straddles(i)) {
            cols[w] = split.plus(i)
            dcoeffs[w] = if (ge) rounded.ceilCoeffs[i] else rounded.floorCoeffs[i]
            w++
            cols[w] = split.minus(i)
            dcoeffs[w] = if (ge) -rounded.floorCoeffs[i] else -rounded.ceilCoeffs[i]
            w++
        } else {
            cols[w] = builder.intColumn(variables[i])
            dcoeffs[w] = if (split.roundsDown(i, ge)) rounded.floorCoeffs[i] else rounded.ceilCoeffs[i]
            w++
        }
    }
    val rhs = if (ge) rounded.floorBound else rounded.ceilBound
    val op = if (ge) LinearOp.GE else LinearOp.LE
    builder.realRow(cols, dcoeffs, op, rhs, strict = false)
}

private class WideRoundingResult(val rounding: WideRounding?)

private class WideRounding(
    val floorCoeffs: DoubleArray,
    val ceilCoeffs: DoubleArray,
    val floorBound: Double,
    val ceilBound: Double,
)

private fun computeWideRounding(row: LinearRow): WideRounding? {
    val constants = row.constants as? IntegralConstants ?: return null
    val exactBound = constants.exactBound
    if (!fitsDouble(exactBound)) return null
    val n = row.size
    val floorCoeffs = DoubleArray(n)
    val ceilCoeffs = DoubleArray(n)
    for (i in 0 until n) {
        val coeff = constants.exactCoeff(i)
        if (!fitsDouble(coeff)) return null
        floorCoeffs[i] = floorToDouble(coeff)
        ceilCoeffs[i] = ceilToDouble(coeff)
    }
    return WideRounding(floorCoeffs, ceilCoeffs, floorToDouble(exactBound), ceilToDouble(exactBound))
}

private const val DOUBLE_CERTAIN_FINITE_BITS = 1023

private fun fitsDouble(x: BigInt): Boolean {
    val bits = x.magnitudeBitLength()
    return when {
        bits <= DOUBLE_CERTAIN_FINITE_BITS -> true
        bits > DOUBLE_CERTAIN_FINITE_BITS + 1 -> false
        else -> x.toDouble().isFinite()
    }
}

private fun floorToDouble(x: BigInt): Double {
    val d = x.toDouble()
    return if (floorBigInt(d) > x) d.nextDown() else d
}

private fun ceilToDouble(x: BigInt): Double {
    val d = x.toDouble()
    return if (floorBigInt(d) < x) d.nextUp() else d
}
