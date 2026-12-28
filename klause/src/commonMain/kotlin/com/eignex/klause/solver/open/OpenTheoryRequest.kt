package com.eignex.klause.solver.open

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl

/**
 * What the open lane's preparation made of a request, with no theory run.
 *
 * @property model the prepared model over the bounds the closing proved, or the request's own where
 *  nothing fired.
 * @property stats source preparation reductions and effort, including unchanged phases.
 * @property closedSides how many open sides the bound closing proved a bound for.
 * @property infeasible whether preparation refuted the model, which is the model's own verdict.
 */
class OpenPreparation internal constructor(
    val model: Problem,
    val stats: PresolveStats?,
    val closedSides: Int,
    val infeasible: Boolean,
)

internal class OpenTheoryRequest(
    val model: Problem,
    // Null requests satisfiability; a value requests optimization.
    val objective: LinearObjective? = null,
    // Whether objective is maximized rather than minimized.
    val maximize: Boolean = false,
    // Decomposition of the untransformed `model`, which a frontend routes and renders by. Preparation
    // retains it only for the identical model and projection binding; transformed sources select their own.
    val componentPlan: ComponentPlan,
    val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    val solutionSetSensitive: Boolean = false,
    val presolveCancellation: ExecutionControl = ExecutionControl.Never,
    // Shared with source passes.
    val presolveBudget: PresolveBudget? = null,
    // Shared ownership preparation, retaining source identity through routing.
    val preparedPlan: PreparedSourcePlan = model.preparedWithComponents(
        componentPlan, objective = objective, maximize = maximize,
    ),
    val linearContext: SourceProofContext? = null,
    private val gapToleranceOverride: OptimalityTolerance? = null,
) {
    constructor(
        model: Problem,
        objective: LinearObjective? = null,
        maximize: Boolean = false,
    ) : this(model, objective, maximize, model.componentPlan())

    // Complete open-theory route that the model declares, before source-safe preparation transforms it.
    val route: ProblemPipeline get() = componentPlan.theoryPipeline

    // Every phase below reads minimize-sense coefficients — source presolve pins a column by their sign —
    // so the request's sense is resolved once, here, rather than at each of them.
    val minimizedObjective: LinearObjective?
        get() = objective?.let { if (maximize) it.negated() else it }

    val gapTolerance: OptimalityTolerance?
        get() = gapToleranceOverride ?: if (linearContext != null) {
            linearContext.semantics?.effective?.optimalityTolerance
        } else preparedPlan.sourceSemantics?.effective?.optimalityTolerance

    // Whether a source-bound descent can execute objective without leaving the admitted theories. Complete affine
    // source capture enables checked bounds, limits and source rays.
    val canMinimize: Boolean
        get() = objective != null &&
            preparedPlan.capabilities.admission(ExecutionStrategy.COMPLETE, ExecutionOperation.OPTIMIZE).runnable

    fun withPresolve(
        config: PresolveConfig,
        solutionSetSensitive: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
        budget: PresolveBudget? = null,
    ): OpenTheoryRequest = OpenTheoryRequest(
        model,
        objective,
        maximize,
        componentPlan,
        config,
        solutionSetSensitive,
        cancellation,
        budget,
        preparedPlan,
        linearContext,
        gapToleranceOverride,
    )

    fun withPreparedPlan(
        plan: PreparedSourcePlan,
        gapTolerance: OptimalityTolerance? = gapToleranceOverride,
    ): OpenTheoryRequest = OpenTheoryRequest(
        model, objective, maximize, componentPlan, presolveConfig, solutionSetSensitive, presolveCancellation,
        presolveBudget, plan, linearContext, gapTolerance,
    )

    // Bind the source owner's complete exact affine premises, objective and original-coordinate semantics.
    fun withLinearAuthority(context: SourceProofContext): OpenTheoryRequest {
        require(objective != null && context.affineObjectiveAvailable)
        require(context.scope.objective?.sense == if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE)
        val coordinates = buildSet {
            repeat(preparedPlan.sourceBoolCount) { add(SourceCoordinate(SourceCoordinate.Kind.Boolean, it)) }
            repeat(preparedPlan.sourceIntCount) { add(SourceCoordinate(SourceCoordinate.Kind.Integer, it)) }
            repeat(preparedPlan.sourceRealCount) { add(SourceCoordinate(SourceCoordinate.Kind.Real, it)) }
        }
        require(context.coordinates == coordinates) { "linear authority requires original source coordinates" }
        return OpenTheoryRequest(model, objective, maximize, componentPlan, presolveConfig, solutionSetSensitive,
            presolveCancellation, presolveBudget, preparedPlan, context, gapToleranceOverride)
    }
}

/** The common execution result for a complete open-model request. */
sealed interface OpenTheoryExecution {
    /** Source interpretation captured for this invocation, absent on an unbound execution. */
    val semantics: EffectiveSourceSemantics?

    /** Satisfiability result for a request without an objective. */
    data class Satisfy(
        /** The satisfiability verdict. */
        val result: OpenTheoryResult,
    ) : OpenTheoryExecution {
        override val semantics: EffectiveSourceSemantics? get() = result.semantics
    }

    /** Optimization result for a request with an objective. */
    data class Optimize(
        /** The optimization verdict. */
        val result: OpenTheoryOptimum,
        override val semantics: EffectiveSourceSemantics? = result.semantics,
    ) : OpenTheoryExecution {
        internal constructor(
            result: OpenTheoryOptimum,
            evidence: OpenEvidence,
            semantics: EffectiveSourceSemantics? = result.semantics,
        ) : this(result, semantics) {
            retainedEvidence = evidence
        }

        private var retainedEvidence = OpenEvidence()
        internal val evidence: OpenEvidence get() = retainedEvidence

        /** Latest accepted source point and exact value, separate from a terminal's private witness. */
        val acceptedIncumbent: SourceIncumbentPublication? get() = evidence.publication
    }
}

internal fun TheoryParams.preparationStopReason(stop: ExecutionControl): TerminationReason =
    if (timeout() || stop.deadline()?.hasPassedNow() == true) TerminationReason.Timeout
    else TerminationReason.Cancelled

// Why a run over plan ends before any engine starts, or null when one may start.
internal fun TheoryParams.startRefusal(plan: PreparedSourcePlan, stop: ExecutionControl): TerminationReason? = when {
    !stop() && plan.decline != PreparedPlanDecline.RESOURCE -> null
    stop() -> preparationStopReason(stop)
    else -> TerminationReason.BudgetExhausted
}

internal fun incompleteOpenExecution(objective: LinearObjective?, reason: TerminationReason): OpenTheoryExecution =
    if (objective == null) OpenTheoryExecution.Satisfy(OpenTheoryResult.Unknown(reason, SolveStats.EMPTY))
    else OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(null, null, reason, SolveStats.EMPTY))

internal fun refutedOpenExecution(objective: LinearObjective?, stats: SolveStats): OpenTheoryExecution =
    if (objective == null) OpenTheoryExecution.Satisfy(OpenTheoryResult.Unsat(stats))
    else OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(stats))
