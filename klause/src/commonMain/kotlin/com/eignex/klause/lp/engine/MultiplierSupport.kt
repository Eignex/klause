package com.eignex.klause.lp.engine

import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// Float multipliers carry rounding noise on rows outside their support, and their entries are ratios of basis minors
// that need not share a representable denominator. The columns the aggregation cancels still determine the entries, so
// they are solved exactly from those columns over the support alone. A result is only a candidate: the caller checks it
// against every live row and bound.
internal fun farkasSupportMultipliers(
    model: LpModel,
    ray: DoubleArray,
    meter: ReconstructionMeter,
): List<BigFraction>? = try {
    SupportSolve(model, ray, meter, objective = false).solve()
} catch (_: ReconstructionStop) {
    null
}

internal fun dualSupportMultipliers(
    model: LpModel,
    duals: DoubleArray,
    meter: ReconstructionMeter,
): List<BigFraction>? = try {
    // Reduced costs are homogeneous once the objective is a row with multiplier minus one.
    SupportSolve(model, duals + -1.0, meter, objective = true).solve()?.let { solved ->
        val scale = solved.last().negated()
        if (scale.signum() <= 0) return@let null
        val inverse = meter.fraction(scale.reciprocal())
        List(duals.size) { meter.fraction(solved[it] * inverse) }
    }
} catch (_: ReconstructionStop) {
    null
}

private class SupportSolve(
    private val model: LpModel,
    private val ray: DoubleArray,
    private val meter: ReconstructionMeter,
    private val objective: Boolean,
) {
    private class Cancellation(val terms: Map<Int, BigFraction>, val required: Boolean)
    private class Pivot(val row: Int, val others: Map<Int, BigFraction>)

    private val pivots = ArrayList<Pivot>()
    private val pivotOf = IntArray(ray.size) { -1 }

    fun solve(): List<BigFraction>? {
        meter.phase = if (objective) ReconstructionPhase.DUAL else ReconstructionPhase.RAY
        meter.step(ray.size.toLong())
        meter.storage(ray.size * 16L)
        val largest = ray.maxOfOrNull(::abs) ?: return null
        if (largest == 0.0 || !largest.isFinite()) return null
        val supported = BooleanArray(ray.size) { abs(ray[it]) > SUPPORT_TOLERANCE * largest }
        if (objective) supported[ray.lastIndex] = true
        // A column with an open side must cancel. Requiring it first keeps an accidental cancellation on a boxed
        // column from displacing it.
        for (equation in cancellations(supported).sortedWith(
            compareBy({ !it.required }, { it.terms.size }),
        )) {
            if (!eliminate(equation)) return null
        }
        return multipliers(supported)
    }

    private fun cancellations(supported: BooleanArray): List<Cancellation> {
        val result = ArrayList<Cancellation>()
        for (column in 0 until model.n) {
            meter.step()
            val terms = LinkedHashMap<Int, BigFraction>()
            model.forEachRationalColumn(column) { row, value ->
                meter.step()
                if (supported[row] && !value.isZero) {
                    meter.storage(64L)
                    terms[row] = value
                }
            }
            if (objective) model.exactCost(column).let { if (!it.isZero) terms[ray.lastIndex] = it }
            if (terms.isEmpty() || !cancels(terms)) continue
            val bounds = model.exactBounds(column)
            if (bounds.fixed) continue
            result += Cancellation(terms, bounds.lower == null || bounds.upper == null)
        }
        return result
    }

    private fun cancels(terms: Map<Int, BigFraction>): Boolean {
        var sum = 0.0
        var magnitude = 0.0
        for ((row, coefficient) in terms) {
            val product = ray[row] * coefficient.toDouble()
            sum += product
            magnitude += abs(product)
        }
        return abs(sum) <= CANCELLATION_TOLERANCE * magnitude
    }

    // False when a column that must cancel contradicts the float ray.
    private fun eliminate(equation: Cancellation): Boolean {
        val reduced = LinkedHashMap(equation.terms)
        while (true) {
            // A pivot's row can hold later pivots but no earlier ones, so the smallest index is final once replaced.
            val next = reduced.keys.filter { pivotOf[it] >= 0 }.minByOrNull { pivotOf[it] } ?: break
            meter.step(reduced.size.toLong())
            val factor = checkNotNull(reduced.remove(next))
            for ((row, coefficient) in pivots[pivotOf[next]].others) {
                val value = meter.fraction((reduced[row] ?: BigFraction.ZERO) + meter.fraction(factor * coefficient))
                if (value.isZero) reduced.remove(row) else reduced[row] = value
            }
        }
        if (reduced.isEmpty()) return true
        if (!cancels(reduced)) return !equation.required
        val row = reduced.keys.maxBy { abs(ray[it] * reduced.getValue(it).toDouble()) }
        val inverse = meter.fraction(reduced.getValue(row).reciprocal().negated())
        meter.storage(64L + reduced.size * 64L)
        pivotOf[row] = pivots.size
        pivots += Pivot(row, reduced.filterKeys { it != row }.mapValues { meter.fraction(it.value * inverse) })
        return true
    }

    private fun multipliers(supported: BooleanArray): List<BigFraction>? {
        val free = IntArrayList()
        for (row in ray.indices) if (supported[row] && pivotOf[row] < 0) free.add(row)
        if (free.isEmpty()) return null
        var scale = 0.0
        for (position in 0 until free.size) scale = maxOf(scale, abs(ray[free[position]]))
        val result = MutableList(ray.size) { BigFraction.ZERO }
        for (position in 0 until free.size) {
            val value = ray[free[position]] / scale
            result[free[position]] = reconstructRational(value, onStep = { meter.step() })
                ?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ofDouble(value) ?: return null
        }
        for (pivot in pivots.asReversed()) {
            var value = BigFraction.ZERO
            for ((row, coefficient) in pivot.others) {
                value = meter.fraction(value + meter.fraction(coefficient * result[row]))
            }
            result[pivot.row] = value
        }
        return result
    }
}

// Relative to the largest entry; a sparse solve leaves residue near unit roundoff times the basis conditioning.
private const val SUPPORT_TOLERANCE = 1e-9

// Relative to the summed magnitude of a column's contributions.
private const val CANCELLATION_TOLERANCE = 1e-7
