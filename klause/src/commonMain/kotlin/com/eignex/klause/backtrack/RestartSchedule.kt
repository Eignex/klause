package com.eignex.klause.backtrack

import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// When to restart, decoupled from the restart action (popping the trail, replaying nogoods, forgetting,
// vivifying), which stays with the caller. Each driver owns its own instance, so detector state is never shared.
internal object RestartSchedule {
    fun from(params: BacktrackParams): SearchRestartPolicy = when {
        params.emaRestart -> DetectedRestartSchedule(EmaRestart())
        params.adaptiveRestart -> DetectedRestartSchedule(GlucoseRestart())
        params.lubyRestartBase != null -> LubySearchRestart(params.lubyRestartBase)
        else -> NoRestartSchedule
    }
}

// Counts the conflicts the traversal records, so the learned store can schedule its reductions on them.
internal class ConflictCountingRestart(val schedule: SearchRestartPolicy) : SearchRestartPolicy by schedule {
    var conflicts = 0L
        private set

    override fun recordConflict(lbd: Int, trailSize: Int) {
        conflicts++
        schedule.recordConflict(lbd, trailSize)
    }
}

internal object NoRestartSchedule : SearchRestartPolicy {
    override fun shouldRestart(decisionsThisRun: Long): Boolean = false
}

internal interface RestartDetector {
    // True when the conflict calls for a restart.
    fun recordConflict(lbd: Int, trailSize: Int): Boolean
}

// No per-run budget: restarts fire on learned-clause quality.
internal class DetectedRestartSchedule(private val detector: RestartDetector) : SearchRestartPolicy {
    private var restartRequested = false

    override fun beginRun() {
        restartRequested = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        if (detector.recordConflict(lbd, trailSize)) restartRequested = true
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

    override fun onRestart() {
        restartRequested = false
    }
}
