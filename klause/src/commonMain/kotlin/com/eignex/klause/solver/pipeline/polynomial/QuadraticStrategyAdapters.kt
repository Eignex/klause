package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticPublicationObserver
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.result.QuadraticOptimizationResult

internal class QuadraticStrategyAdapters(
    private val request: PolynomialTheoryRequest,
    private val model: SharedPolynomialModel,
    private val objective: QuadraticObjectiveSpec,
    private val sense: ObjectiveSense,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val engine: FiniteEngine,
    private val cores: Int = 1,
    private val publication: QuadraticPublicationObserver? = null,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    fun execute(): QuadraticOptimizationResult {
        val assumptions = quadraticAssumptions(params, engine)
        if (engine == FiniteEngine.FIXED || (engine != FiniteEngine.MIXED && cores == 1)) {
            return NonlinearRealWorkerAdapter.Quadratic(
                request, model, objective, sense, params, native, engine, bnbTuning, backtrackTuning, lpEngineTuning,
            )
                .also { worker ->
                    worker.onAccepted = publication?.let { observer -> { point -> observer.accepted(point) } }
                }.execute()
        }
        val plan = request.preparedPlan.withObjective(objective, sense)
        val invocation = request.preparedPlan.quadraticEngineInvocation(objective, sense, assumptions)
        return QuadraticPortfolioInvocation(plan, objective, sense, params, native, engine, cores,
            assumptions, invocation, request.gapTolerance)
            .execute(onAccepted = { publication?.accepted(it.objective, it.version) }) { strategy, slot, scope, read ->
                val controls = params.copy(maximumWork = null, cancellation = scope.polynomial,
                    strategy = params.strategy.copy(
                        backtrack = slot.backtrack(params.strategy.backtrack),
                        localSearch = slot.localSearch(params.strategy.localSearch)))
                val worker = slot.own(
                    NonlinearRealWorkerAdapter.Quadratic(
                        request,
                        model,
                        objective,
                        sense,
                        controls,
                        scope,
                        strategy.engine,
                        bnbTuning,
                        backtrackTuning,
                        lpEngineTuning,
                    ),
                )
                worker.readIncumbent = read
                worker.worker(strategy, plan)
            }
    }
}
