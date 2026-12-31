package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import kotlin.math.abs

// Cost perturbation for dual-degenerate stalls: shifts nonbasic costs in their dual-feasible directions while keeping
// basic, fixed and free column costs unchanged, so the current dual vector stays feasible for the perturbed LP.
// P. E. Gill, W. Murray, M. A. Saunders and M. H. Wright, "A practical anti-cycling procedure for linearly constrained
// optimization", Math. Program. 45 (1989), https://doi.org/10.1007/BF01589114; A. Koberstein, "Progress in the dual
// simplex algorithm for solving large scale LP problems: techniques for a fast and stable implementation", Comput.
// Optim. Appl. 41 (2008), https://doi.org/10.1007/s10589-007-9115-0.
@InternalKlauseApi
class SimplexCostPerturbation(
    private val status: Array<VarStatus>,
    private val observations: SimplexObservations,
    private val tieSeed: Long,
    private val tolerance: Double = SIMPLEX_TOLERANCE,
    private val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private var perturbed: DoubleArray? = null
    var rounds: Int = 0
        private set

    val active: Boolean get() = perturbed != null

    fun costAt(numerical: LpScalingView, column: Int): Double = perturbed?.get(column) ?: numerical.costD(column)

    @Suppress("ReturnCount")
    fun install(
        model: LpModel,
        numerical: LpScalingView,
        pricing: SimplexPhasePricing,
        work: LpWork,
    ): Boolean {
        if (rounds >= tuning.perturbationMaxRounds) return false
        val numVars = model.numVars
        val products = pricing.columnProducts(pricing.objectiveDuals())
        work.add(numVars.toLong())
        val current = perturbed
        val next = DoubleArray(numVars) { current?.get(it) ?: numerical.costD(it) }
        val round = rounds + 1
        val multiplier = roundMultiplier(round)
        val scale = tuning.perturbationBaseScale * multiplier
        val floor = perturbationMinFloor(tolerance) * multiplier
        var shifted = 0
        for (j in 0 until numVars) {
            val side = status[j]
            if (side == VarStatus.BASIC || side == VarStatus.FREE || model.fixed(j)) continue
            pricing.chargeColumn(j)
            val costMag = abs(numerical.costD(j))
            val updated = shiftedCost(
                side,
                next[j],
                next[j] - products[j],
                costMag,
                (floor + scale * costMag) * unitPerturbation(j, round),
            )
            if (!updated.isFinite()) return false
            next[j] = updated
            shifted++
        }
        if (shifted == 0) return false
        perturbed = next
        rounds = round
        observations.numericalMetrics.dualPerturbations++
        return true
    }

    fun clear() {
        perturbed = null
        rounds = 0
    }

    private fun shiftedCost(
        side: VarStatus,
        baseCost: Double,
        reduced: Double,
        costMag: Double,
        magnitude: Double,
    ): Double {
        if (!reduced.isFinite()) return Double.NaN
        val healLimit = tuning.perturbationMaxHealRatio * maxOf(1.0, costMag)
        return when (side) {
            VarStatus.AT_LOWER -> {
                val heal = if (reduced < 0.0) -reduced else 0.0
                if (heal > healLimit) Double.NaN else baseCost + heal + magnitude
            }

            VarStatus.AT_UPPER -> {
                val heal = if (reduced > 0.0) reduced else 0.0
                if (heal > healLimit) Double.NaN else baseCost - heal - magnitude
            }

            else -> baseCost
        }
    }

    private fun roundMultiplier(round: Int): Double = when (round) {
        1 -> 1.0
        2 -> 10.0
        else -> 100.0
    }

    // SplitMix64 finalizer: G. L. Steele, D. Lea and C. H. Flood, "Fast splittable pseudorandom number
    // generators", OOPSLA 2014, https://doi.org/10.1145/2660193.2660195.
    private fun unitPerturbation(column: Int, round: Int): Double {
        var value = tieSeed + GOLDEN_GAMMA * (column.toLong() + 1L + ROUND_STRIDE * round.toLong())
        value = (value xor (value ushr 30)) * MIX_MULTIPLIER_1
        value = (value xor (value ushr 27)) * MIX_MULTIPLIER_2
        val mixed = value xor (value ushr 31)
        val unit = (mixed ushr 11).toDouble() * UNIT_DOUBLE_SCALE
        return 1.0 + 9.0 * unit
    }

    private companion object {
        const val ROUND_STRIDE: Long = 1_000_003L
        const val GOLDEN_GAMMA: Long = -7046029254386353131L
        const val MIX_MULTIPLIER_1: Long = -4658895280553007687L
        const val MIX_MULTIPLIER_2: Long = -7723592293110705685L
        const val UNIT_DOUBLE_SCALE: Double = 1.0 / (1L shl 53).toDouble()
    }
}
