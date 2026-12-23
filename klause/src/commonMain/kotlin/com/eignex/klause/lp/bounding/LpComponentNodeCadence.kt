package com.eignex.klause.lp.bounding

// Cheap component solves can earn frequent consultations whose whole-source work offers little pruning.
// A new owner or tighter cutoff reopens the observation window.
internal class LpComponentNodeCadence {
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
                LpEffortLadder(LpEffort.BOUND, warmup = COMPONENT_LADDER_WINDOW, window = COMPONENT_LADDER_WINDOW)
            }
        }
        cutoff = bound
        return ladder
    }
}
