package com.eignex.klause.portfolio

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

internal class WeightedClauseWorkers(
    private val source: WeightedClauseSource,
    private val hard: BakedProblem,
    private val scenario: PortfolioScenario,
    private val hasCompletePeers: Boolean,
    private val cancellation: ExecutionControl,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
    completePools: (WeightedClauseRelaxation) -> SharedPools?,
) {
    val objective = WeightedClauseObjective(source)
    val identity = ModelIdentity.of(source)

    private val scorer by lazy { WeightedClauseOccurrences.prepare(source, cancellation) }
    private val localProjection by lazy { LocalSearchPreparation(hard, null, Mutex(scenario.cores != 1)) }
    private val complete by lazy { WeightedClauseRelaxation.prepare(hard, objective, cancellation) }
    private val privatePools by lazy { complete?.let(completePools) }
    private val privateInvocation by lazy {
        complete?.let { view ->
            val plan = view.problem.prepareExecutionPlan(
                view.objective, preferFinite = true, cancellation = cancellation,
            )
            if (cancellation()) null else EngineInvocation(plan, ModelIdentity.of(view.problem, view.objective))
        }
    }

    fun materialize(
        config: WorkerConfig,
        index: Int,
        armId: Int,
        seed: Long,
        onEvent: ((String, SearchEvent) -> Unit)?,
    ): PortfolioWorker {
        fun site(problem: BakedProblem, pools: SharedPools?) =
            WorkerSite(problem, index, armId, seed, onEvent = onEvent, pools = pools, realArithmetic = realArithmetic)
        if (config is LocalSearchWorkerConfig && config.recipe.feasibleDescent != FeasibleDescent.RatchetAsConstraint) {
            val occurrences = scorer ?: return cancelled(config, armId)
            val share = scenario.engine != EngineMix.LOCAL_SEARCH && hasCompletePeers
            val relaxation = if (share) complete ?: return cancelled(config, armId) else null
            val pools = if (share) privatePools else null
            return config.materializeWeighted(
                site(hard, pools), objective, occurrences, localProjection, relaxation, identity,
            )
        }
        val relaxation = complete ?: return cancelled(config, armId)
        if (config is AlnsWorkerConfig) {
            val occurrences = scorer ?: return cancelled(config, armId)
            return config.materializeWeighted(
                site(hard, privatePools), objective, occurrences, localProjection, relaxation, cancellation,
            )
        }
        val invocation = privateInvocation ?: return cancelled(config, armId)
        val worker = config.materialize(site(relaxation.problem, privatePools), relaxation.objective, null)
        return PortfolioBuilder.bindRuntime(worker, invocation)
            .projectWeightedClauses(identity, relaxation, cancellation)
    }

    private fun cancelled(config: WorkerConfig, armId: Int): PortfolioWorker =
        PortfolioWorker.ofMinimize(config.label, armId) { _, _, _, _ ->
            sequenceOf(MinimizeResult.Unknown(TerminationReason.Cancelled))
        }.bindEvidence(identity, provesResults = false)
}
