package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi

// Runtime per-node simplex effort, cheapest first: the counterpart of the static LpTiming tiers. CUTS adds
// during-search separation (EXHAUSTIVE), BOUND is the bare LP prune (MEDIUM), and OFF runs no node LP. The
// FAST combinatorial bounds are outside this ladder.
@InternalKlauseApi
enum class LpEffort {
    OFF,
    BOUND,
    CUTS,
    ;

    @InternalKlauseApi
    companion object {
        fun ceiling(cutsPermitted: Boolean): LpEffort = if (cutsPermitted) CUTS else BOUND
    }
}

// Starts at the emphasis ceiling `top`; a tumbling window demotes one rung when its prunes fall below
// minWindowPrunes scaled by the rung's cost (cutCostWeight for CUTS), and a demoted ladder re-probes the
// next rung up on exponential backoff. Count-based, so deterministic. Every rung is sound; dropping effort
// loses pruning, not solutions.
@InternalKlauseApi
class LpEffortLadder(
    private val top: LpEffort,
    private val warmup: Int = LpBoundingTuning.DEFAULT.ladderWarmup,
    private val window: Int = LpBoundingTuning.DEFAULT.ladderWindow,
    private val minWindowPrunes: Int = 1,
    private val cutCostWeight: Int = LpBoundingTuning.DEFAULT.ladderCutCostWeight,
    private val reprobeBase: Int = LpBoundingTuning.DEFAULT.ladderReprobeBase,
    private val reprobeMax: Int = LpBoundingTuning.DEFAULT.ladderReprobeMax,
    private val floor: LpEffort = LpBoundingTuning.DEFAULT.ladderFloor,
) {
    private val rungs = LpEffort.entries
    private var ceiling = top
    private var current = top
    private var runEffort = top
    private var totalSolves = 0

    private var windowSolves = 0
    private var windowPrunes = 0

    private var sinceLastProbe = 0
    private var reprobeDelay = reprobeBase
    private var probing = false

    // Excludes the transient re-probe rung.
    val rung: LpEffort get() = current

    val effort: LpEffort get() = runEffort

    val cutsEnabled: Boolean get() = runEffort == LpEffort.CUTS

    // Eligibility constrains effort without renewing reward windows or the re-probe clock.
    fun setCutsSupported(supported: Boolean) {
        ceiling = if (supported) top else minOf(top, LpEffort.BOUND)
        current = minOf(current, ceiling)
        runEffort = minOf(runEffort, ceiling)
        if (probing && runEffort == current) probing = false
    }

    // Advances the re-probe clock, so call it exactly once per LP-eligible node.
    fun shouldRun(): Boolean {
        if (current.ordinal < ceiling.ordinal && reprobeDelay != Int.MAX_VALUE) {
            sinceLastProbe++
            if (sinceLastProbe >= reprobeDelay) {
                probing = true
                runEffort = rungs[current.ordinal + 1]
                return true
            }
        }
        runEffort = current
        return current != LpEffort.OFF
    }

    fun record(pruned: Boolean) {
        totalSolves++
        if (probing) {
            // A pruning re-probe promotes; otherwise the backoff doubles up to its cap.
            probing = false
            sinceLastProbe = 0
            if (pruned) {
                current = rungs[current.ordinal + 1]
                windowSolves = 0
                windowPrunes = 0
                reprobeDelay = reprobeBase
            } else {
                reprobeDelay = if (reprobeDelay > reprobeMax / 2) reprobeMax else reprobeDelay * 2
            }
            return
        }
        windowSolves++
        if (pruned) windowPrunes++
        if (totalSolves >= warmup && windowSolves >= window) {
            if (windowPrunes < minWindowPrunes * costWeight(current) && current > floor) {
                current = rungs[current.ordinal - 1]
                sinceLastProbe = 0
                reprobeDelay = reprobeBase
            }
            windowSolves = 0
            windowPrunes = 0
        }
    }

    private fun costWeight(e: LpEffort): Int = if (e == LpEffort.CUTS) cutCostWeight else 1
}
