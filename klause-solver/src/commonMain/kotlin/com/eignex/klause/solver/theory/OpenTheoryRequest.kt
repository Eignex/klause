package com.eignex.klause.solver.theory
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.ExecutionStrategy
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
    val componentPlan: ComponentPlan = model.componentPlan(),
    val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    val solutionSetSensitive: Boolean = false,
    val presolveCancellation: ExecutionControl = ExecutionControl.Never,
    // Shared with source passes.
    val presolveBudget: PresolveBudget? = null,
    // Shared ownership preparation, retaining source identity through routing.
    val preparedPlan: PreparedSourcePlan = model.preparedWithComponents(
        componentPlan, objective = objective, maximize = maximize,
    ),
    private val gapToleranceOverride: OptimalityTolerance? = null,
) {
    // Complete open-theory route that the model declares, before source-safe preparation transforms it.
    val route: ProblemPipeline get() = componentPlan.theoryPipeline

    // Every phase below reads minimize-sense coefficients — source presolve pins a column by their sign —
    // so the request's sense is resolved once, here, rather than at each of them.
    val minimizedObjective: LinearObjective?
        get() = objective?.let { if (maximize) it.negated() else it }

    val gapTolerance: OptimalityTolerance?
        get() = gapToleranceOverride ?: preparedPlan.sourceSemantics?.effective?.optimalityTolerance

    // Whether a source-bound descent can execute objective without leaving the admitted theories.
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
        gapToleranceOverride,
    )

    fun withPreparedPlan(
        plan: PreparedSourcePlan,
        gapTolerance: OptimalityTolerance? = gapToleranceOverride,
    ): OpenTheoryRequest = OpenTheoryRequest(
        model, objective, maximize, componentPlan, presolveConfig, solutionSetSensitive, presolveCancellation,
        presolveBudget, plan, gapTolerance,
    )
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
