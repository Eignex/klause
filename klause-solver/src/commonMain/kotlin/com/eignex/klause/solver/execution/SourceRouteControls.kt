package com.eignex.klause.solver.execution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceValue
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
import com.eignex.util.numbers.BigFraction

// One execution of a selected route. `witnesses` is set only for a route that validates its own candidates. `onScope`
// receives the stop a route adds to the request's own, and whether the claims of the run hold for the whole source: a
// finite solve with its own tolerance check, or a search under assumptions, decides only a part of it.
internal class SourceRouteRun(
    val request: SourceExecutionRequest,
    val callbacks: SourceExecutionCallbacks,
    val witnesses: SourceWitnessPublication?,
    val onScope: ((ExecutionControl, Boolean) -> Unit)?,
) {
    val invocation: PreparedSourceInvocation = request.invocation
}

internal fun TheoryParams.boundTo(invocation: PreparedSourceInvocation): TheoryParams = copy(
    cancellation = invocation.containingCancellation(cancellation),
    timeout = timeout.includingStop(invocation.containingDeadline(timeout)),
)

// `own` with the invocation's stop, accounted to the invocation when it carries no accounting itself.
internal fun PreparedSourceInvocation.containingCancellation(own: ExecutionControl): ExecutionControl =
    own.withAccounting(if (own.accounting != null) own else cancellation).includingStop(cancellation)

// Why no engine may run `plan`, or null when one may.
internal fun PreparedSourceInvocation.declineReason(plan: PreparedSourcePlan): TerminationReason? {
    val decline = plan.decline
        ?: return TerminationReason.Unsupported.takeIf { arithmetic == SourceArithmetic.UNSUPPORTED }
    return when {
        nativeDeadline()() -> TerminationReason.Timeout
        cancellation() -> TerminationReason.Cancelled
        decline == PreparedPlanDecline.RESOURCE -> TerminationReason.BudgetExhausted
        else -> TerminationReason.Unsupported
    }
}

internal fun PreparedSourceInvocation.declineBeforeExecution(plan: PreparedSourcePlan): SourceExecutionResult? =
    declineReason(plan)?.let { declined(it) }

internal val PreparedSourceInvocation.sourceSense: ObjectiveSense
    get() = if (maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE

internal fun PreparedSourceInvocation.nativeDeadline(): ExecutionControl =
    cancellation.deadline()?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never

// A working objective value in the source's own units. The working objective is the source's times a positive scale.
internal fun PreparedSourceInvocation.sourceUnits(working: BigFraction): BigFraction {
    val scale = linearSource?.view?.objectiveScale ?: return working
    return if (scale == BigFraction.ONE) working else working * scale.reciprocal()
}

// A minimized working value, as engines hold it, in the source's direction and units.
internal fun PreparedSourceInvocation.sourceValue(minimized: BigFraction): SourceValue =
    SourceValue.Rational(sourceUnits(if (maximizeSourceObjective) minimized.negated() else minimized))

// The inverse of `sourceValue`, for a result that states its values as the engines hold them.
@InternalKlauseApi
fun PreparedSourceInvocation.minimizedValue(source: BigFraction): BigFraction {
    val working = linearSource?.view?.objectiveScale?.let { source * it } ?: source
    return if (maximizeSourceObjective) working.negated() else working
}
