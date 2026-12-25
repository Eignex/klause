package com.eignex.klause.bound

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl

internal class SchedulingCheckResult(
    val infeasible: Boolean,
    val completed: Boolean,
    val workSpent: Long,
    val explanation: (() -> IntArray?)? = null,
)

// Proves the live domains admit no schedule and explains it as a conflict clause for LP-nogood learning.
internal interface SchedulingFeasibilityBound {
    fun check(
        session: PropagationSession,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): SchedulingCheckResult

    fun isInfeasible(
        session: PropagationSession,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): Boolean = check(session, cancellation, workBudget).infeasible

    fun explain(
        session: PropagationSession,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): IntArray? = check(session, cancellation, workBudget).let {
        if (it.infeasible) it.explanation?.invoke() else null
    }
}
