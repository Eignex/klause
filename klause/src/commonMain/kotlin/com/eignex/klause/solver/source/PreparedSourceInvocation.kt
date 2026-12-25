package com.eignex.klause.solver.source

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.SourceDefinitionReferences
import com.eignex.klause.solver.plan.StrategyAdmission
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.remapped
import com.eignex.klause.solver.plan.sourceCoordinates
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class SourceRouteSelection(
    val request: SourceSetupRequest,
    val route: SourceProblemRoute,
    val cancellation: ExecutionControl,
    val linearSource: PreparedLinearSource? = null,
    val workingDefinitionReferences: SourceDefinitionReferences? = null,
    val deferredMetadata: Any? = null,
    val exactObjectiveValue: ((Sample) -> BigFraction)? = null,
    val factorQuadratic: PreparedFactorQuadratic? = null,
) {
    fun withDeferred(
        metadata: Any?,
        exactObjective: ((Sample) -> BigFraction)?,
    ): SourceRouteSelection = if (metadata == null && exactObjective == null) {
        this
    } else {
        SourceRouteSelection(
            request, route, cancellation, linearSource, workingDefinitionReferences,
            metadata ?: deferredMetadata, exactObjective ?: exactObjectiveValue, factorQuadratic,
        )
    }
    val source: SourceAttachment get() = request.source
    val operation: ExecutionOperation get() = request.operation

    val preparedPlan: PreparedSourcePlan? = when (route) {
        is SourceProblemRoute.Finite -> route.preparedPlan
        is SourceProblemRoute.OpenTheory -> route.preparedPlan
        is SourceProblemRoute.Polynomial -> route.preparedPlan
        is SourceProblemRoute.IntegerPolynomial -> route.preparedPlan
        is SourceProblemRoute.Functions -> route.preparedPlan
        is SourceProblemRoute.UnsupportedOpen -> route.preparedPlan
        is SourceProblemRoute.Declined, SourceProblemRoute.Refuted -> null
    }

    val admission: StrategyAdmission? = preparedPlan?.capabilities?.admission(request.engine, operation)

    val arithmetic: SourceArithmetic = sourceArithmetic(request, route, linearSource, factorQuadratic)

    private val finite = route as? SourceProblemRoute.Finite

    init {
        require(finite == null || finite.preparedPlan.belongsTo(source.originalSource)) {
            "setup selected an unrelated source"
        }
    }

    val finiteObjective: LinearObjective? = finite?.let { selected ->
        val unitObjective = selected.preparedPlan.workingLinearObjective.takeIf { source.weightedClauses != null }
        request.finiteObjective(linearSource?.objective ?: request.objective ?: unitObjective)
    }

    val finiteSearchHints: SearchHints? = finite?.let { selected ->
        source.searchHints?.let { hints ->
            selected.preparedPlan.sourceCoordinates(cancellation)?.let { hints.remapped(it, cancellation) }
        }
    }
}

/** Source, operation and selected plan, fixed before setup returns. */
class PreparedSourceInvocation internal constructor(
    internal val selection: SourceRouteSelection,
) {
    internal constructor(
        request: SourceSetupRequest,
        route: SourceProblemRoute,
        cancellation: ExecutionControl,
        linearSource: PreparedLinearSource? = null,
    ) : this(SourceRouteSelection(request, route, cancellation, linearSource))

    internal val request: SourceSetupRequest get() = selection.request
    internal val cancellation: ExecutionControl get() = selection.cancellation
    internal val linearSource: PreparedLinearSource? get() = selection.linearSource
    internal val factorQuadratic: PreparedFactorQuadratic? get() = selection.factorQuadratic

    internal val route: SourceProblemRoute get() = selection.route

    /** Name of the selected route, for reports and not for selecting anything; [executionKind] serves that. */
    val routeName: String get() = route.reportedName

    /** Why preparation left the source without a run, or null when an engine runs. For reports, not for selection. */
    val declineReason: TerminationReason? get() = route.preparationDecline

    /** Theory of an open linear source, or null on every other route. For reports, not for selection. */
    val theoryPipeline: ProblemPipeline? get() = (route as? SourceProblemRoute.OpenTheory)?.request?.route

    /** Arithmetic that decides this source, chosen once with its route. */
    val arithmetic: SourceArithmetic get() = selection.arithmetic

    /** Canonical source attachment whose identity and interpretation bound this invocation. */
    val source: SourceAttachment get() = selection.source

    /** Operation captured before any worker can be constructed. */
    val operation: ExecutionOperation get() = selection.operation

    // Absent when source deductions refuted the source.
    internal val preparedPlan: PreparedSourcePlan? get() = selection.preparedPlan

    /** Captured strategy admission; transformed models retain their own execution admission. */
    val admission: StrategyAdmission? get() = selection.admission

    /** Format-specific immutable metadata produced when preparing a [DeferredSource], if any. */
    val deferredMetadata: Any? get() = selection.deferredMetadata

    /** Exact original-coordinate objective evaluator supplied by deferred preparation, if any. */
    val exactObjectiveValue: ((Sample) -> BigFraction)? get() = selection.exactObjectiveValue

    /** Diagnostic detail captured when source preparation declined, if any. */
    val declineDetail: String? get() = (route as? SourceProblemRoute.Declined)?.detail

    internal val canonicalPolynomial: Boolean
        get() = (route as? SourceProblemRoute.Polynomial)?.form?.isCanonical == true

    private val finite: FiniteSolveShape? = originalShape()
        ?.also { it.bindSourceInvocation(this) }

    private fun originalShape(): FiniteSolveShape? = (route as? SourceProblemRoute.Finite)?.let { selected ->
        FiniteSolveShape(
            problem = selected.problem,
            optimize = operation == ExecutionOperation.OPTIMIZE,
            maximize = request.maximize,
            linearObjective = selection.finiteObjective,
            searchHints = selection.finiteSearchHints,
            callerObjective = request.callerObjective,
            componentPlan = selected.componentPlan,
            preparedPlan = selected.preparedPlan,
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

internal fun PreparedSourceInvocation.containingDeadline(timeout: ExecutionControl): ExecutionControl {
    val end = cancellation.deadline() ?: return ExecutionControl.Never
    return if (timeout.deadline() == end) ExecutionControl.Never else ExecutionControl.until(end)
}

// Companions decide their working model exactly, which a tolerance source admits only when the user requested its exact
// tolerance envelope: numerical mode never reverts to exact.
internal val PreparedSourceInvocation.requestsFiniteNumericalCompanions: Boolean
    get() = linearSource != null && arithmetic == SourceArithmetic.EXACT

internal val PreparedSourceInvocation.requestsNumericalJointRepair: Boolean
    get() = operation == ExecutionOperation.OPTIMIZE && arithmetic == SourceArithmetic.NUMERICAL &&
        linearSource?.view?.model?.let { it.numIntVars + it.numBoolVars > 0 && it.numRealVars > 0 } == true
