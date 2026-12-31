package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.CheckedLongOverflowException

@InternalKlauseApi
class SchedulingCheckResult(
    val infeasible: Boolean,
    val completed: Boolean,
    val workSpent: Long,
    val explanation: (() -> IntArray?)? = null,
)

// Proves the live domains admit no schedule and explains it as a conflict clause for LP-nogood learning.
@InternalKlauseApi
interface SchedulingFeasibilityBound {
    fun check(
        session: PropagationSession,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): SchedulingCheckResult
}

// Runs `refute` on each view until one yields an explanation of its infeasibility or the budget stops the check.
// An overflow must not wrap into a spurious "infeasible", so it reports "cannot prove infeasible".
internal inline fun <V> refuteAny(
    views: List<V>,
    cancellation: ExecutionControl,
    workBudget: Long,
    refute: (V, BoundWorkMeter) -> (() -> IntArray)?,
): SchedulingCheckResult {
    val meter = BoundWorkMeter(cancellation, workBudget)
    for (view in views) {
        val explanation = try {
            refute(view, meter)
        } catch (_: CheckedLongOverflowException) {
            null
        }
        if (explanation != null) return SchedulingCheckResult(true, completed = true, meter.spent, explanation)
        if (meter.stopped) return SchedulingCheckResult(infeasible = false, completed = false, meter.spent)
    }
    return SchedulingCheckResult(infeasible = false, completed = true, meter.spent)
}
