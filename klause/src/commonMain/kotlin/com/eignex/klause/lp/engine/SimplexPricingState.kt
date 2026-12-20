package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector

// Dual edge weights γ_i for leaving selection: exact dual steepest edge (Forrest & Goldfarb 1992)
// when sparse and initialized from an all-logical basis or carried weights, switching to verified
// Devex when weight FTRANs become dense or carried weights are unavailable.
internal class SimplexPricingState(m: Int, numVars: Int) {
    val gamma = DoubleArray(m) { 1.0 }
    val order = IntArray(numVars)
    val scratch = IntArray(numVars)
    var steepestEdge: Boolean = false
        private set
    var weightsValid: Boolean = false
        private set
    var pendingWeightPrefix: Int = -1
        private set
    private var denseWeightSolves = 0

    fun initSteepestEdge() {
        gamma.fill(1.0)
        steepestEdge = true
        weightsValid = true
        pendingWeightPrefix = -1
        denseWeightSolves = 0
    }

    fun installSteepestEdge(weights: DoubleArray) {
        weights.copyInto(gamma)
        steepestEdge = true
        weightsValid = true
        pendingWeightPrefix = -1
        denseWeightSolves = 0
    }

    fun installPartialSteepestEdge(prefixWeights: DoubleArray) {
        prefixWeights.copyInto(gamma)
        steepestEdge = false
        weightsValid = false
        pendingWeightPrefix = prefixWeights.size
        denseWeightSolves = 0
    }

    fun setPendingWeight(row: Int, trueWeight: Double) {
        gamma[row] = if (trueWeight.isFinite() && trueWeight > MIN_WEIGHT) trueWeight else MIN_WEIGHT
    }

    fun finishSteepestEdge() {
        steepestEdge = true
        weightsValid = true
        pendingWeightPrefix = -1
        denseWeightSolves = 0
    }

    fun initDevex() {
        gamma.fill(1.0)
        steepestEdge = false
        weightsValid = true
        pendingWeightPrefix = -1
        denseWeightSolves = 0
    }

    fun resetDevexReference() {
        if (!steepestEdge) gamma.fill(1.0)
    }

    fun invalidateWeights() {
        weightsValid = false
        steepestEdge = false
        pendingWeightPrefix = -1
        denseWeightSolves = 0
    }

    fun exportWeights(): DoubleArray? = if (steepestEdge && weightsValid) gamma.copyOf() else null

    // Updates exact γ_i = ||B⁻ᵀ e_i||₂² after replacing basis slot [r] with [alpha] = B⁻¹ A_q using
    // [trueWeight] = ||ρ||₂² and [tau] = B⁻¹ ρ. Returns true if dense [tau] triggered a switch to Devex.
    fun updateDse(
        alpha: IndexedVector,
        tau: IndexedVector?,
        r: Int,
        trueWeight: Double,
        pivotRowNorm: Double,
    ): Boolean {
        if (tau != null && tau.size >= MIN_ADAPTIVE_ROWS) {
            if (tau.density > DSE_MAX_DENSITY) {
                if (++denseWeightSolves >= DSE_DENSE_SWITCH_COUNT) {
                    initDevex()
                    return true
                }
            } else if (denseWeightSolves > 0) {
                denseWeightSolves--
            }
        }
        val pivot = alpha[r]
        val rScale = pivotRowNorm / pivot
        val pivotWeight = rScale * rScale
        if (tau != null) {
            alpha.forEachStored { i, v ->
                if (i != r) {
                    val ratio = v / pivot
                    val updated = gamma[i] + ratio * (ratio * trueWeight - 2.0 * tau[i])
                    gamma[i] = if (updated.isFinite() && updated > MIN_WEIGHT) updated else MIN_WEIGHT
                }
            }
        }
        gamma[r] = if (pivotWeight.isFinite() && pivotWeight > MIN_WEIGHT) pivotWeight else MIN_WEIGHT
        return false
    }

    fun updateDevex(alpha: IndexedVector, r: Int) {
        val pivot = alpha[r]
        val tau = gamma[r]
        val pivotSq = pivot * pivot
        alpha.forEachStored { i, v ->
            if (i != r) {
                val ratio = v / pivot
                val cand = ratio * ratio * tau
                if (cand > gamma[i]) gamma[i] = cand
            }
        }
        gamma[r] = maxOf(tau / pivotSq, 1.0)
    }

    fun correctWeight(row: Int, trueWeight: Double) {
        val floor = if (steepestEdge) MIN_WEIGHT else 1.0
        gamma[row] = if (trueWeight.isFinite() && trueWeight > floor) trueWeight else floor
    }

    private companion object {
        const val MIN_WEIGHT: Double = 1e-4
        const val MIN_ADAPTIVE_ROWS: Int = 32
        const val DSE_MAX_DENSITY: Double = 0.08
        const val DSE_DENSE_SWITCH_COUNT: Int = 6
    }
}
