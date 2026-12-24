package com.eignex.klause.solver.execution

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.containingDeadline
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

internal fun TheoryParams.boundTo(invocation: PreparedSourceInvocation): TheoryParams = copy(
    cancellation = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else invocation.cancellation,
    ).includingStop( invocation.cancellation),
    timeout = timeout.includingStop( invocation.containingDeadline(timeout)),
)

internal fun PreparedSourceInvocation.declineBeforeExecution(
    plan: PreparedSourcePlan,
): SourceExecutionResult.Declined? {
    plan.decline?.let { decline ->
        return SourceExecutionResult.Declined(
            this,
            when {
                nativeDeadline()() -> TerminationReason.Timeout
                cancellation() -> TerminationReason.Cancelled
                decline == PreparedPlanDecline.RESOURCE -> TerminationReason.BudgetExhausted
                else -> TerminationReason.Unsupported
            },
        )
    }
    return if (arithmetic == SourceArithmetic.UNSUPPORTED) {
        SourceExecutionResult.Declined(this, TerminationReason.Unsupported)
    } else {
        null
    }
}

internal val PreparedSourceInvocation.sourceSense: ObjectiveSense
    get() = if (maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE

internal fun PreparedSourceInvocation.nativeDeadline(): ExecutionControl =
    cancellation.deadline()?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never
