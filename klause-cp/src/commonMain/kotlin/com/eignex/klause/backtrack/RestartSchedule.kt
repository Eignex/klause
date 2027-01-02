package com.eignex.klause.backtrack

import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.LubySearchRestart
import com.eignex.klause.solver.search.SearchRestartPolicy

// When to restart, decoupled from the restart action (popping the trail, replaying nogoods, forgetting,
// vivifying), which stays with the caller. Each driver owns its own instance, so detector state is never shared.
internal object RestartSchedule {
    fun from(params: BacktrackParams): SearchRestartPolicy = when {
        params.emaRestart -> EmaSearchRestart()
        params.adaptiveRestart -> GlucoseRestart()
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
