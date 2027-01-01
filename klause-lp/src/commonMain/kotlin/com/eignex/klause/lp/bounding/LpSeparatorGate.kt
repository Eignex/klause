package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi

// One LpEffortLadder per separator family, whose only rung below the top runs nothing: a family that returns no
// violated cut over a whole window is disabled, then re-probed and re-enabled by a productive round. Skipping
// a separator loses tightening, never a solution. State is indexed by position in the separator list.
@InternalKlauseApi
class LpSeparatorGate(
    count: Int,
    warmup: Int = LpBoundingTuning.DEFAULT.ladderWarmup,
    window: Int = LpBoundingTuning.DEFAULT.ladderWindow,
    reprobeBase: Int = LpBoundingTuning.DEFAULT.ladderReprobeBase,
    reprobeMax: Int = LpBoundingTuning.DEFAULT.ladderReprobeMax,
) {
    private val families = Array(count) {
        LpEffortLadder(LpEffort.BOUND, warmup, window, reprobeBase = reprobeBase, reprobeMax = reprobeMax)
    }

    // Advances a disabled family's re-probe clock, so call exactly once per round.
    fun shouldRun(i: Int): Boolean = families[i].shouldRun()

    fun record(i: Int, productive: Boolean) = families[i].record(productive)

    // Excludes the transient re-probe round.
    fun isEnabled(i: Int): Boolean = families[i].rung != LpEffort.OFF
}
