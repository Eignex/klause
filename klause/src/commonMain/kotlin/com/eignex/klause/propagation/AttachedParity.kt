package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.AffineXorPropagator
import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray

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
            state.nativeConflictClause = -1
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

    private fun conflictLevelsOf(state: PropagationState, reason: IntArray?): IntArray {
        if (reason == null || reason.isEmpty()) return emptyIntArray()
        val levels = state.levelScratch
        levels.clear()
        for (literal in reason) {
            val level = state.booleanReasons.levelAt(Lit.variable(literal))
            if (level > 0) levels.add(level)
        }
        return if (levels.isEmpty()) emptyIntArray() else levels.toIntArray()
    }
}
