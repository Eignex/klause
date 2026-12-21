package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.AffineXorPropagator
import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet

// Per-session in-search GaussianXor component attached to a live PropagationState at a safe root.
// Fires alongside native or general clause propagation and explains deductions and conflicts with
// minimal assigned-support clauses over the original Boolean namespace.
internal class AttachedParity(val factor: GaussianXor) {
    private val seed: AffineXorSeed = checkNotNull(factor.affineSeed) {
        "in-search GaussianXor requires an affine seed"
    }
    private val propagator = AffineXorPropagator(seed)
    private val cache = AffineXorPropagator.Cache(seed)

    fun propagate(state: PropagationState, cancellation: ExecutionControl): IntArray? {
        if (cache.valid && cache.trailHead >= state.boolPinOrder.size) return null
        val previousCancellation = state.finiteWork.cancellation
        state.finiteWork.cancellation = cancellation
        state.currentFactor = -1
        state.currentLevel = state.levelToDecisionVar.size
        try {
            if (propagator.propagateIncremental(state, cache)) return null
            val reason = cache.conflict
            state.nativeConflictReason = reason
            state.conflictLevels = conflictLevelsOf(state, reason)
            return state.conflictLevels
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            cache.valid = false
            return null
        } finally {
            state.finiteWork.cancellation = previousCancellation
            state.currentFactor = -1
        }
    }

    fun onBoolUnassigned(variable: Int) {
        if (seed.localIndex(variable) >= 0) cache.valid = false
    }

    fun onTrailTruncated(pinOrderSize: Int) {
        if (cache.trailHead > pinOrderSize) cache.trailHead = pinOrderSize
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(this, seed.modeledBytes(), true)
        cache.sharingMemory(sample)
    }

    private fun conflictLevelsOf(state: PropagationState, reason: IntArray?): IntArray {
        if (reason == null || reason.isEmpty()) return emptyIntArray()
        val levels = IntHashSet()
        for (literal in reason) {
            val level = state.booleanReasons.levelAt(Lit.variable(literal))
            if (level > 0) levels.add(level)
        }
        return levels.toIntArray()
    }
}
