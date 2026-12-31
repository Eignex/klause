package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.execution.forWorker
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.execution.within
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.startRefusal
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl

internal fun linearNeighborhoodInvocation(
    model: Problem,
    params: TheoryParams,
    objective: LinearObjective?,
    cores: Int,
    preparedSource: PreparedSourcePlan? = null,
    sourceObjective: OpenSourceObjective? = null,
    publication: SourcePublicationObserver? = null,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenTheoryExecution {
    val count = cores.coerceAtLeast(1)
    val stop = params.cancellation or params.timeout
    val prepared = preparedSource ?: model.prepareExecutionPlan(objective, cancellation = stop)
    params.startRefusal(prepared, stop)?.let { return incompleteOpenExecution(objective, it) }
    val source = prepared.originalSource as? Problem ?: model
    val identity = ModelIdentity.of(source, objective)
    val context = sourceObjective?.context
    val binding = EngineInvocation(prepared, identity, objective,
        scope = context?.scope, condition = context?.scope?.condition)
    val factories = List(count) { index ->
        binding.neighborhoodFactory(index, source, params, stop, lpTuning, afterIncumbent = false)
    }
    val portfolio = PortfolioInvocation(prepared, factories,
        PortfolioInvocationControls(parallelism = count, workerSeed = params.randomSeed, cancellation = stop,
            nodeBudget = params.nodeBudget),
        PortfolioEvidence(identity, openWitnessVerifier(source, objective, sourceObjective?.context, stop,
            prepared, params.nodeBudget, lpTuning))
            .bindInvocation(binding, stop))
    return portfolio.use {
        if (objective == null) {
            val result = it.solve(stop)
            check(result !is SolveResult.Unsat) { "a heuristic neighborhood cannot refute the source" }
            return@use OpenTheoryExecution.Satisfy(result.openResult())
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

internal fun EngineInvocation.neighborhoodFactory(
    armId: Int,
    source: Problem,
    params: TheoryParams,
    stop: ExecutionControl,
    lpTuning: LpTuning,
    afterIncumbent: Boolean,
): PortfolioArmFactory {
    val label = "alns/exact-neighborhood"
    val descriptor = if (afterIncumbent) PortfolioWorkerDescriptor(
        label, armId, ArmFamily.Lns, withInstructions = true, startAfterIncumbent = true,
        permitsSourceProofs = false, evidenceModel = model,
    ) else null
    return PortfolioArmFactory(this, armId, ArmFamily.Lns, descriptor) { slot ->
        val local = if (afterIncumbent) params.forWorker(slot) else params.within(slot)
        val adapter = slot.own(OpenExactNeighborhood(source, local, linearObjective, preparedPlan, lpTuning,
            invocation = { this }))
        neighborhoodAlnsWorker(
            label, armId, ArmFamily.Lns, linearObjective, stop, timeout = params.timeout,
            exhausted = { adapter.exhausted }, declined = { adapter.declined },
            open = { adapter.search(slot.seed, maximumImprovementMoves = params.alnsIterations.toLong()) },
        ).bindEvidence(model, provesResults = false)
    }
}
