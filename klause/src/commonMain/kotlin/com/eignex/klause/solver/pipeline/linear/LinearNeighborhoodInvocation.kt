package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.neighborhood.exactNeighborhoodWorker
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan

internal fun linearNeighborhoodInvocation(
    model: Problem,
    params: TheoryParams,
    objective: LinearObjective?,
    adaptive: Boolean,
    cores: Int,
    preparedSource: PreparedSourcePlan? = null,
    sourceObjective: OpenSourceObjective? = null,
    publication: SourcePublicationObserver? = null,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): OpenTheoryExecution {
    val count = cores.coerceAtLeast(1)
    val stop = params.cancellation or params.timeout
    val prepared = preparedSource ?: model.prepareExecutionPlan(objective, cancellation = stop)
    if (stop() || prepared.decline == PreparedPlanDecline.RESOURCE) return incompleteOpenExecution(objective,
        if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
    val source = prepared.originalSource as? Problem ?: model
    val identity = ModelIdentity.of(source, objective)
    val context = sourceObjective?.context
    val binding = EngineInvocation(prepared, identity, objective,
        scope = context?.scope, condition = context?.scope?.condition)
    val factories = List(count) { index ->
        PortfolioArmFactory(prepared, index, if (adaptive) ArmFamily.Lns else ArmFamily.LocalSearch,
            binding = { SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs) }) { slot ->
            val local = params.copy(openWorkLimit = slot.nativeAllowance(params.openWorkLimit),
                maxLeaves = slot.nativeAllowance(params.maxLeaves),
                maxDecisions = slot.nativeAllowance(params.maxDecisions),
                maxFlips = slot.heuristicAllowance(params.maxFlips),
                maxInstructions = params.maxInstructions?.let(slot::heuristicAllowance),
                nodeBudget = slot.nodeBudget)
            lateinit var worker: PortfolioWorker
            val adapter = slot.own(OpenExactNeighborhood(source, local, objective, prepared, lpEngineTuning,
                invocation = { worker.evidenceInvocation }))
            worker = exactNeighborhoodWorker(if (adaptive) "alns/exact-neighborhood" else "ls/exact-neighborhood",
                index, if (adaptive) ArmFamily.Lns else ArmFamily.LocalSearch,
                objective, stop, timeout = params.timeout, exhausted = { adapter.exhausted },
                declined = { adapter.declined },
                open = {
                    adapter.search(adaptive, slot.seed,
                        maximumImprovementMoves = if (adaptive) params.alnsIterations.toLong() else null)
                })
                .bindEvidence(identity, provesResults = false)
            worker
        }
    }
    val portfolio = PortfolioInvocation(prepared, factories,
        PortfolioInvocationControls(parallelism = count, workerSeed = params.randomSeed, cancellation = stop,
            nodeBudget = params.nodeBudget),
        PortfolioEvidence(identity, openWitnessVerifier(source, objective, sourceObjective?.context, stop,
            prepared, params.nodeBudget, lpEngineTuning))
            .bindInvocation(binding, stop))
    return portfolio.use {
        if (objective == null) {
            val result = it.solve(stop)
            return@use OpenTheoryExecution.Satisfy(when (result) {
                is SolveResult.Sat -> OpenTheoryResult.Sat(
                    OpenTheoryAssignment.Sampled(result.assignment), result.stats,
                )
                is SolveResult.Unsat -> error("a heuristic neighborhood cannot refute the source")
                is SolveResult.Unknown -> OpenTheoryResult.Unknown(result.reason, result.stats)
            })
        }
        val values = sourceObjective ?: OpenSourceObjective(objective)
        val incumbents = values.incumbents()
        val result = it.minimize(stop, null, incumbents, onAccepted = { accepted ->
            publication?.accepted(accepted.assignment,
                SourceValue.Rational(accepted.objective.source), accepted.version)
        })
        check(result !is MinimizeResult.Infeasible) { "a heuristic neighborhood cannot refute the source" }
        OpenTheoryExecution.Optimize(values.incomplete(result, incumbents))
    }
}
