package com.eignex.klause.lp.primal

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl

// Which primal heuristics run at a node of one search, and in what order. It counts the attempts so that each heuristic
// keeps its cadence over the whole tree.
@InternalKlauseApi
class LpHeuristicSchedule(private val tuning: LpPrimalTuning) {
    private var rensAttempts = 0L
    private var divingAttempts = 0L
    private var rinsAttempts = 0L
    private var localBranchingAttempts = 0L
    private var pumpAttempts = 0L
    private var rootPumpAttempted = false

    // The best of `found` and what the heuristics due at `depth` reach. `guided` says that an incumbent stands,
    // `trails` that a point does not improve on it. With `anyPoint` the first point ends the run.
    @Suppress("LongParameterList", "CyclomaticComplexMethod")
    fun <W : Any> run(
        depth: Int,
        found: W?,
        guided: Boolean,
        anyPoint: Boolean,
        stop: ExecutionControl,
        better: (W, W) -> Boolean,
        trails: (W) -> Boolean,
        rens: (best: W?) -> W?,
        dive: () -> W?,
        rins: (best: W?) -> W?,
        localBranching: (best: W?) -> W?,
        pump: (attempt: Long) -> W?,
    ): W? {
        var best = found

        fun adopt(candidate: W?) {
            val standing = best
            if (candidate != null && (standing == null || better(candidate, standing))) best = candidate
        }

        fun needsPoint(): Boolean = best?.let(trails) ?: true

        if (needsPoint() && !stop() && (depth == 0 || rensAttempts++ % tuning.rensCadence == 0L)) {
            adopt(rens(best))
            if (anyPoint && best != null) return best
        }
        if (needsPoint() && !stop() && (depth == 0 || divingAttempts++ % tuning.divingCadence == 0L)) {
            adopt(dive())
            if (anyPoint && best != null) return best
        }
        if (!anyPoint && (guided || best != null) && !stop()) {
            val beforeRins = best
            if (depth == 0 || rinsAttempts++ % tuning.rinsCadence == 0L) adopt(rins(best))
            if (best === beforeRins && !stop() &&
                localBranchingAttempts++ % tuning.localBranchingCadence == 0L
            ) {
                adopt(localBranching(best))
            }
        }
        val runPump = best == null && !guided && !stop() && if (depth == 0) {
            !rootPumpAttempted
        } else {
            ++pumpAttempts % tuning.pumpPeriodicCadence == 0L
        }
        if (runPump) {
            if (depth == 0) rootPumpAttempted = true
            adopt(pump(pumpAttempts))
        }
        return best
    }
}
