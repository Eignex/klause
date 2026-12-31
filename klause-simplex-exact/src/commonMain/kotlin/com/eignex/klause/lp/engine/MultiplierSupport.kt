package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// Float multipliers carry rounding noise on rows outside their support, and their entries are ratios of basis minors
// that need not share a representable denominator. The columns the aggregation cancels still determine the entries, so
// they are solved exactly from those columns over the support alone. A result is only a candidate: the caller checks it
// against every live row and bound.
@InternalKlauseApi
fun farkasSupportMultipliers(
    model: LpModel,
    ray: DoubleArray,
    meter: ReconstructionMeter,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): List<BigFraction>? = try {
    SupportSolve(model, ray, meter, objective = false, tuning = tuning).solve()
} catch (_: ReconstructionStop) {
    null
}

@InternalKlauseApi
fun dualSupportMultipliers(
    model: LpModel,
    duals: DoubleArray,
    meter: ReconstructionMeter,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    onBudgetStop: (() -> Unit)? = null,
): List<BigFraction>? = try {
    // Reduced costs are homogeneous once the objective is a row with multiplier minus one.
    SupportSolve(model, duals + -1.0, meter, objective = true, tuning = tuning).solve()?.let { solved ->
        val scale = solved.last().negated()
        if (scale.signum() <= 0) return@let null
        val inverse = meter.fraction(scale.reciprocal())
        List(duals.size) { meter.fraction(solved[it] * inverse) }
    }
} catch (_: ReconstructionStop) {
    onBudgetStop?.invoke()
    null
}

private class SupportSolve(
    private val model: LpModel,
    private val ray: DoubleArray,
    private val meter: ReconstructionMeter,
    private val objective: Boolean,
    private val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private class Terms(val rows: IntArray, val values: List<BigFraction>)
    private class Cancellation(val terms: Terms, val required: Boolean)
    private class Pivot(val row: Int, val others: Terms)

    private val pivots = ArrayList<Pivot>()
    private val pivotOf = IntArray(ray.size) { -1 }

    // The equation being reduced, scattered by row. A cancelled row keeps its zero so it is listed once in touched.
    private val scattered = arrayOfNulls<BigFraction>(ray.size)
    private val touched = IntArrayList()

    fun solve(): List<BigFraction>? {
        meter.phase = if (objective) ReconstructionPhase.DUAL else ReconstructionPhase.RAY
        meter.step(ray.size.toLong())
        meter.storage(ray.size * 24L)
        val largest = ray.maxOfOrNull(::abs) ?: return null
        if (largest == 0.0 || !largest.isFinite()) return null
        val supported = BooleanArray(ray.size) { abs(ray[it]) > MULTIPLIER_SUPPORT_TOLERANCE * largest }
        if (objective) supported[ray.lastIndex] = true
        // A column with an open side must cancel. Requiring it first keeps an accidental cancellation on a boxed
        // column from displacing it.
        for (equation in cancellations(supported).sortedWith(
            compareBy({ !it.required }, { it.terms.rows.size }),
        )) {
            if (!eliminate(equation)) return null
        }
        return multipliers(supported)
    }

    private fun cancellations(supported: BooleanArray): List<Cancellation> {
        val result = ArrayList<Cancellation>()
        for (column in 0 until model.n) {
            meter.step()
            clearScattered()
            model.forEachRationalColumn(column) { row, value ->
                meter.step()
                if (supported[row] && !value.isZero) {
                    meter.storage(64L)
                    scatter(row, value)
                }
            }
            if (objective) model.exactCost(column).let { if (!it.isZero) scatter(ray.lastIndex, it) }
            if (touched.isEmpty() || !cancels()) continue
            val bounds = model.exactBounds(column)
            if (bounds.fixed) continue
            result += Cancellation(gather(), bounds.lower == null || bounds.upper == null)
        }
        return result
    }

    private fun clearScattered() {
        for (position in 0 until touched.size) scattered[touched[position]] = null
        touched.clear()
    }

    private fun scatter(row: Int, value: BigFraction) {
        if (scattered[row] == null) touched.add(row)
        scattered[row] = value
    }

    private fun gather(except: Int = -1, factor: BigFraction? = null): Terms {
        val rows = IntArrayList(touched.size)
        val values = ArrayList<BigFraction>(touched.size)
        for (position in 0 until touched.size) {
            val row = touched[position]
            val value = checkNotNull(scattered[row])
            if (row == except || value.isZero) continue
            rows.add(row)
            values += if (factor == null) value else meter.fraction(value * factor)
        }
        return Terms(rows.toIntArray(), values)
    }

    private fun cancels(): Boolean {
        var sum = 0.0
        var magnitude = 0.0
        for (position in 0 until touched.size) {
            val row = touched[position]
            val product = ray[row] * checkNotNull(scattered[row]).toDouble()
            sum += product
            magnitude += abs(product)
        }
        return abs(sum) <= multiplierCancellationTolerance() * magnitude
    }

    // False when a column that must cancel contradicts the float ray.
    private fun eliminate(equation: Cancellation): Boolean {
        clearScattered()
        for (index in equation.terms.rows.indices) scatter(equation.terms.rows[index], equation.terms.values[index])
        while (true) {
            val next = earliestPivot()
            if (next < 0) break
            meter.step(touched.size.toLong())
            val pivot = pivots[next]
            val factor = checkNotNull(scattered[pivot.row])
            scattered[pivot.row] = BigFraction.ZERO
            for (index in pivot.others.rows.indices) {
                val row = pivot.others.rows[index]
                val product = meter.fraction(factor * pivot.others.values[index])
                scatter(row, scattered[row]?.let { meter.fraction(it + product) } ?: product)
            }
        }
        val row = largestContribution()
        if (row < 0) return true
        if (!cancels()) return !equation.required
        val inverse = meter.fraction(checkNotNull(scattered[row]).reciprocal().negated())
        meter.storage(64L + touched.size * 64L)
        pivotOf[row] = pivots.size
        pivots += Pivot(row, gather(except = row, factor = inverse))
        return true
    }

    // A pivot's row can hold later pivots but no earlier ones, so the smallest index is final once replaced.
    private fun earliestPivot(): Int {
        var earliest = -1
        for (position in 0 until touched.size) {
            val row = touched[position]
            val pivot = pivotOf[row]
            if (pivot >= 0 && (earliest < 0 || pivot < earliest) && !checkNotNull(scattered[row]).isZero) {
                earliest = pivot
            }
        }
        return earliest
    }

    private fun largestContribution(): Int {
        var largest = -1
        var magnitude = -1.0
        for (position in 0 until touched.size) {
            val row = touched[position]
            val value = checkNotNull(scattered[row])
            if (value.isZero) continue
            val contribution = abs(ray[row] * value.toDouble())
            if (contribution > magnitude) {
                largest = row
                magnitude = contribution
            }
        }
        return largest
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
            result[free[position]] = reconstructRational(
                value,
                maxDenominator = tuning.reconstructionMaxDenominator,
                maxTerms = tuning.reconstructionMaxTerms,
                onStep = { meter.step() },
            )?.fraction() ?: BigFraction.ofDouble(value) ?: return null
        }
        for (pivot in pivots.asReversed()) {
            var value = BigFraction.ZERO
            for (index in pivot.others.rows.indices) {
                val product = meter.fraction(pivot.others.values[index] * result[pivot.others.rows[index]])
                value = meter.fraction(value + product)
            }
            result[pivot.row] = value
        }
        return result
    }
}
