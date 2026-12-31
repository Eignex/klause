package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

// One cut `Σ coefficients(t)·x(columns(t)) <= rhs` in the structural columns of an `ExactLpModel` / `LpModel`,
// violated by the point it separates by `efficacy` in units of its norm. Tableau rows and model rows both end here.
@InternalKlauseApi
class ModelCut(
    val columns: IntArray,
    val coefficients: DoubleArray,
    val rhs: Double,
    val efficacy: Double,
    val global: Boolean,
    val integerCut: Cut? = null,
    val exactCoefficients: List<BigFraction>? = null,
    val exactRhs: BigFraction? = null,
) {
    fun toScopedRow(id: Long): LpScopedRow {
        val terms = ExactLpRowTerms.fromColumns(columns) { idx ->
            exactCoefficients?.get(idx)?.let(ExactLpNumber::of)
                ?: ExactLpNumber.ofIeee(coefficients[idx])
        }
        val bound = exactRhs?.let(ExactLpNumber::of) ?: ExactLpNumber.ofIeee(rhs)
        val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        return LpScopedRow(id, terms, bound, slack, ExactLpRow(global = global))
    }
}

// Distance, in units of the cut's norm, by which a point with activity `lhs` violates `lhs <= rhs`; null when it
// does not exceed `minimum`.
@InternalKlauseApi
fun cutEfficacy(lhs: Double, rhs: Double, normSquared: Double, minimum: Double): Double? {
    val norm = sqrt(normSquared)
    if (norm <= 0.0) return null
    return ((lhs - rhs) / norm).takeIf { it.isFinite() && it > minimum }
}

// Upper enclosure of `rhs - a·b`.
@InternalKlauseApi
fun minusProductUp(rhs: Double, a: Double, b: Double): Double = (rhs - (a * b).nextDown()).nextUp()

// Collects a numerical `<=` row term by term and finishes it as a cut. Terms arrive over shifted columns
// `z = x - seat` or, on the upper side, `z = seat - x`, and every rounding step relaxes the row.
@InternalKlauseApi
class NumericalCutRow(rhs: Double, private val primal: DoubleArray, capacity: Int) {
    private val columns = IntArrayList(capacity)
    private val coefficients = ArrayList<Double>(capacity)
    private var lhs = 0.0
    private var normSquared = 0.0
    private var maxAbs = 0.0
    private var minAbs = Double.POSITIVE_INFINITY

    var rhs: Double = rhs
        private set
    val isEmpty: Boolean get() = columns.isEmpty()

    fun columnArray(): IntArray = columns.toIntArray()

    fun coefficientArray(): DoubleArray = DoubleArray(coefficients.size) { coefficients[it] }

    // Adds `alpha·z` for `z` in `[0, span]`. A tiny positive term is dropped and a tiny negative one is relaxed
    // over the span; false when the row stays valid only with a term it cannot carry.
    fun addShifted(
        column: Int,
        alpha: Double,
        upper: Boolean = false,
        seat: Double = 0.0,
        span: Double = Double.POSITIVE_INFINITY,
    ): Boolean {
        if (!alpha.isFinite()) return false
        if (alpha >= 0.0 && alpha <= TABLEAU_CUT_MIN_COEFF) return true
        if (alpha < 0.0 && alpha > -TABLEAU_CUT_MIN_COEFF) {
            if (!span.isFinite()) return false
            rhs = minusProductUp(rhs, alpha, span)
            return rhs.isFinite()
        }
        if (seat != 0.0) {
            rhs = if (upper) minusProductUp(rhs, alpha, seat) else (rhs + (alpha * seat).nextUp()).nextUp()
        }
        return add(column, if (upper) -alpha else alpha)
    }

    fun add(column: Int, coefficient: Double): Boolean {
        if (!coefficient.isFinite() || !rhs.isFinite()) return false
        maxAbs = maxOf(maxAbs, abs(coefficient))
        minAbs = minOf(minAbs, abs(coefficient))
        columns.add(column)
        coefficients.add(coefficient)
        if (column in primal.indices) lhs += coefficient * primal[column]
        normSquared += coefficient * coefficient
        return true
    }

    // Null when the row is ill-conditioned or the point does not violate it by `minEfficacy`.
    fun finish(minEfficacy: Double, global: Boolean): ModelCut? {
        if (isEmpty || maxAbs > TABLEAU_CUT_MAX_COEFF || minAbs < TABLEAU_CUT_MIN_COEFF ||
            maxAbs / minAbs > TABLEAU_CUT_MAX_DYNAMISM
        ) {
            return null
        }
        // Soundly relax subnormal right-hand sides upward (`a·x <= rhs`) so rounding near zero
        // never emits 1074-bit exact rationals or subnormal scaling inputs.
        val relaxedRhs = if (rhs != 0.0 && abs(rhs) < MIN_NORMAL) {
            if (rhs < 0.0) 0.0 else NEGLIGIBLE_DUAL
        } else {
            rhs
        }
        val efficacy = cutEfficacy(lhs, relaxedRhs, normSquared, minEfficacy) ?: return null
        val order = argsortByIntKey(columns.size) { columns[it] }
        return ModelCut(
            columns = IntArray(order.size) { columns[order[it]] },
            coefficients = DoubleArray(order.size) { coefficients[order[it]] },
            rhs = relaxedRhs,
            efficacy = efficacy,
            global = global,
        )
    }
}

// The exact counterpart of `NumericalCutRow`: no term is dropped or relaxed, and a value wider than `maxBits`
// abandons the row.
@InternalKlauseApi
class ExactCutRow(private var rhs: BigFraction, private val primal: DoubleArray, private val maxBits: Int) {
    private val columns = IntArrayList()
    private val exact = ArrayList<BigFraction>()
    private val coefficients = ArrayList<Double>()
    private var lhs = 0.0
    private var normSquared = 0.0

    fun addShifted(
        column: Int,
        alpha: BigFraction,
        upper: Boolean = false,
        seat: BigFraction = BigFraction.ZERO,
    ): Boolean {
        if (alpha.isZero) return true
        if (alpha.maxBitLength() > maxBits) return false
        rhs = if (upper) rhs - alpha * seat else rhs + alpha * seat
        if (rhs.maxBitLength() > maxBits) return false
        val coefficient = if (upper) alpha.negated() else alpha
        val rounded = coefficient.toDouble()
        if (!rounded.isFinite() || rounded == 0.0) return false
        columns.add(column)
        exact.add(coefficient)
        coefficients.add(rounded)
        if (column in primal.indices) lhs += rounded * primal[column]
        normSquared += rounded * rounded
        return true
    }

    // Columns ascend in the cut, which row comparison and row insertion rely on.
    fun finish(minEfficacy: Double, global: Boolean): ModelCut? {
        if (columns.isEmpty()) return null
        val roundedRhs = rhs.toDouble()
        val efficacy = cutEfficacy(lhs, roundedRhs, normSquared, minEfficacy) ?: return null
        val order = argsortByIntKey(columns.size) { columns[it] }
        return ModelCut(
            columns = IntArray(order.size) { columns[order[it]] },
            coefficients = DoubleArray(order.size) { coefficients[order[it]] },
            rhs = roundedRhs,
            efficacy = efficacy,
            global = global,
            exactCoefficients = List(order.size) { exact[order[it]] },
            exactRhs = rhs,
        )
    }
}
