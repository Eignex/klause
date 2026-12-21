package com.eignex.klause.backtrack

import com.eignex.klause.solver.search.SearchRestartPolicy
import com.eignex.klause.util.lubyN

// When to restart, decoupled from the restart action (popping the trail, replaying nogoods, forgetting,
// vivifying), which stays with the caller. Each driver owns its own instance, so detector state is never shared.
internal interface RestartSchedule : SearchRestartPolicy {
    override fun beginRun() {}

    override fun recordConflict(lbd: Int, trailSize: Int) {}

    override fun shouldRestart(decisionsThisRun: Long): Boolean

    override fun onRestart() {}

    // Called on the first feasible solution and each improving one.
    override fun onSolution() {}

    companion object {
        fun from(params: BacktrackParams): RestartSchedule = when {
            params.emaRestart -> EmaRestartSchedule()
            params.adaptiveRestart -> AdaptiveRestartSchedule()
            params.lubyRestartBase != null -> LubyRestartSchedule(params.lubyRestartBase)
            else -> NoRestartSchedule
        }
    }
}

// Counts the conflicts the traversal records, so the learned store can schedule its reductions on them.
internal class ConflictCountingRestart(val schedule: RestartSchedule) : RestartSchedule by schedule {
    var conflicts = 0L
        private set

    override fun recordConflict(lbd: Int, trailSize: Int) {
        conflicts++
        schedule.recordConflict(lbd, trailSize)
    }
}

internal object NoRestartSchedule : RestartSchedule {
    override fun shouldRestart(decisionsThisRun: Long): Boolean = false
}

// Runs `lubyN(idx) · base` decisions per run (Luby, Sinclair and Zuckerman, "Optimal speedup of Las Vegas
// algorithms", Inf. Process. Lett. 47, 1993, https://doi.org/10.1016/0020-0190(93)90029-9).
internal class LubyRestartSchedule(private val base: Long) : RestartSchedule {
    private var lubyIdx = 1L
    private var perRunBudget = Long.MAX_VALUE

    override fun beginRun() {
        // Saturate instead of overflowing on a large lubyIdx.
        val limit = lubyN(lubyIdx)
        perRunBudget = if (limit > Long.MAX_VALUE / base) Long.MAX_VALUE else limit * base
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = decisionsThisRun >= perRunBudget

    override fun onRestart() {
        lubyIdx++
    }
}

// GlucoseRestart detector, no per-run budget: restarts fire on learned-clause quality.
internal class AdaptiveRestartSchedule : RestartSchedule {
    private val glucose = GlucoseRestart()
    private var restartRequested = false

    override fun beginRun() {
        restartRequested = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        if (glucose.recordConflict(lbd, trailSize)) restartRequested = true
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

    override fun onRestart() {
        restartRequested = false
    }
}

// EmaRestart detector, no per-run budget.
internal class EmaRestartSchedule : RestartSchedule {
    private val ema = EmaRestart()
    private var restartRequested = false

    override fun beginRun() {
        restartRequested = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        if (ema.recordConflict(lbd, trailSize)) restartRequested = true
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

    override fun onRestart() {
        restartRequested = false
    }
}
