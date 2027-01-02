package com.eignex.klause.solver.source
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.StrategyAdmission
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.remapped
import com.eignex.klause.solver.plan.sourceCoordinates
import com.eignex.klause.source.DeferredSourceOutcome
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.source.SourceDefinitionReferences
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Source, operation and selected plan, fixed before setup returns. */
class PreparedSourceInvocation internal constructor(
    internal val request: SourceSetupRequest,
    internal val route: SourceProblemRoute,
    @InternalKlauseApi
    val cancellation: ExecutionControl,
    internal val linearSource: PreparedLinearSource? = null,
    internal val workingDefinitionReferences: SourceDefinitionReferences? = null,
    /**
     * Format-specific immutable metadata produced when preparing a
     * [com.eignex.klause.source.DeferredSource], if any.
     */
    val deferredMetadata: Any? = null,
    /** Exact original-coordinate objective evaluator supplied by deferred preparation, if any. */
    val exactObjectiveValue: ((Sample) -> BigFraction)? = null,
    internal val factorQuadratic: PreparedFactorQuadratic? = null,
) {
    internal fun withDeferred(ready: DeferredSourceOutcome.Ready): PreparedSourceInvocation =
        if (ready.metadata == null && ready.exactObjectiveValue == null) this else PreparedSourceInvocation(
            request, route, cancellation, linearSource, workingDefinitionReferences,
            ready.metadata ?: deferredMetadata, ready.exactObjectiveValue ?: exactObjectiveValue, factorQuadratic,
        )

    /** Name of the selected route, for reports and not for selecting anything; [executionKind] serves that. */
    val routeName: String get() = route.reportedName

    /** Why preparation left the source without a run, or null when an engine runs. For reports, not for selection. */
    val declineReason: TerminationReason? get() = route.preparationDecline

    /** Theory of an open linear source, or null on every other route. For reports, not for selection. */
    val theoryPipeline: ProblemPipeline? get() = (route as? SourceProblemRoute.OpenTheory)?.request?.route

    @InternalKlauseApi
    fun supportsStrategyControls(supportsOpen: Boolean, supportsPolynomial: Boolean): Boolean {
        val optimizing = operation == ExecutionOperation.OPTIMIZE
        return when (route) {
            is SourceProblemRoute.Finite -> admission?.runnable == true

            is SourceProblemRoute.OpenTheory, is SourceProblemRoute.UnsupportedOpen,
            is SourceProblemRoute.NativeSession -> supportsOpen

            is SourceProblemRoute.Polynomial, is SourceProblemRoute.IntegerPolynomial ->
                !optimizing && supportsPolynomial

            is SourceProblemRoute.Functions -> optimizing || supportsPolynomial

            is SourceProblemRoute.Declined, SourceProblemRoute.Refuted -> true
        }
    }

    /** Canonical source attachment whose identity and interpretation bound this invocation. */
    val source: SourceAttachment get() = request.source

    /** Operation captured before any worker can be constructed. */
    val operation: ExecutionOperation get() = request.operation

    internal val preparedPlan: PreparedSourcePlan? = route.preparedPlan

    /** Captured strategy admission; transformed models retain their own execution admission. */
    val admission: StrategyAdmission? = preparedPlan?.capabilities?.admission(request.engine, operation)

    /** Arithmetic that decides this source, chosen once with its route. */
    val arithmetic: SourceArithmetic = sourceArithmetic(request, route, linearSource, factorQuadratic)

    internal val canonicalPolynomial: Boolean
        get() = (route as? SourceProblemRoute.Polynomial)?.form?.isCanonical == true

    private val finite: FiniteSolveShape? = (route as? SourceProblemRoute.Finite)?.let { selected ->
        val plan = selected.preparedPlan
        require(plan.belongsTo(source.originalSource)) { "setup selected an unrelated source" }
        val unitObjective = plan.workingLinearObjective.takeIf { source.weightedClauses != null }
        FiniteSolveShape(
            problem = selected.problem,
            optimize = operation == ExecutionOperation.OPTIMIZE,
            maximize = request.maximize,
            linearObjective = request.finiteObjective(linearSource?.objective ?: request.objective ?: unitObjective),
            searchHints = source.searchHints?.let { hints ->
                plan.sourceCoordinates(cancellation)?.let { hints.remapped(it, cancellation) }
            },
            callerObjective = request.callerObjective,
            componentPlan = selected.componentPlan,
            preparedPlan = plan,
            sourceInvocation = this,
        )
    }

    /** Bounded problem a finite route solves, in source variables. */
    val finiteProblem: Problem get() = finiteShape().problem

    /** Objective a finite route minimizes, negated for a maximization, or null without a linear one. */
    val finiteObjective: LinearObjective? get() = finiteShape().linearObjective

    internal fun finiteShape(): FiniteSolveShape =
        requireNotNull(finite) { "source setup did not select a finite route" }

    internal fun requireFiniteExecution(shape: FiniteSolveShape, engine: FiniteEngine, operation: ExecutionOperation) {
        require(shape === finite) { "finite shape belongs to a different source invocation" }
        require(engine == request.engine) { "finite engine differs from its source operation binding" }
        require(
            this.operation in setOf(
                ExecutionOperation.SATISFY,
                ExecutionOperation.OPTIMIZE,
                ExecutionOperation.ENUMERATE,
            ),
        ) {
            "operation has no finite solve execution surface"
        }
        require(operation == this.operation) {
            "finite execution differs from its captured operation"
        }
    }
}

internal fun SourceSetupRequest.declinedInvocation(
    stop: ExecutionControl,
    reason: TerminationReason = TerminationReason.Cancelled,
    detail: String? = null,
    linearSource: PreparedLinearSource? = null,
): PreparedSourceInvocation = PreparedSourceInvocation(this, declined(reason, detail), stop, linearSource)

internal fun PreparedSourceInvocation.containingDeadline(timeout: ExecutionControl): ExecutionControl {
    val end = cancellation.deadline() ?: return ExecutionControl.Never
    return if (timeout.deadline() == end) ExecutionControl.Never else ExecutionControl.until(end)
}

internal val PreparedSourceInvocation.requestsNumericalJointRepair: Boolean
    get() = operation == ExecutionOperation.OPTIMIZE && arithmetic == SourceArithmetic.NUMERICAL &&
        linearSource?.view?.model?.let { it.numIntVars + it.numBoolVars > 0 && it.numRealVars > 0 } == true
