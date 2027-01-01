package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi

// Cheap component solves can earn frequent consultations whose whole-source work offers little pruning.
// A new owner or tighter cutoff reopens the observation window.
@InternalKlauseApi
class LpComponentNodeCadence(private val tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT) {
    private var owner: Any? = null
    private var cutoff = Double.POSITIVE_INFINITY
    private var ladder: LpEffortLadder? = null

    fun shouldRun(currentOwner: Any?, bound: Double): Boolean =
        observeOwner(currentOwner, bound)?.shouldRun() ?: true

    fun record(currentOwner: Any?, bound: Double, pruned: Boolean) {
        observeOwner(currentOwner, bound)?.record(pruned)
    }

    private fun observeOwner(currentOwner: Any?, bound: Double): LpEffortLadder? {
        if (currentOwner !== owner || bound < cutoff) {
            owner = currentOwner
            ladder = currentOwner?.let {
                LpEffortLadder(
                    LpEffort.BOUND,
                    warmup = tuning.componentLadderWindow,
                    window = tuning.componentLadderWindow,
                    reprobeBase = tuning.ladderReprobeBase,
                    reprobeMax = tuning.ladderReprobeMax,
                )
            }
        }
        cutoff = bound
        return ladder
    }
}
