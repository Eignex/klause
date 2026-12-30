package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticPublicationObserver
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.countingAdmitted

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
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val sourceArms: List<SourceSolveArm> = emptyList(),
) {
    fun execute(): QuadraticOptimizationResult {
        val assumptions = quadraticAssumptions(params, engine)
        if (engine == FiniteEngine.FIXED || (engine != FiniteEngine.MIXED && cores == 1)) {
            return NonlinearRealWorkerAdapter.Quadratic(
                request, model, objective, sense, params, native, engine, tuning,
            )
                .also { worker ->
                    worker.onAccepted = publication?.let { observer -> { point -> observer.accepted(point) } }
                }.execute()
        }
        val plan = request.preparedPlan.withObjective(objective, sense)
        val invocation = request.preparedPlan.quadraticEngineInvocation(objective, sense, assumptions)
        return QuadraticPortfolioInvocation(plan, objective, sense, params, native, engine, cores,
            assumptions, invocation, request.gapTolerance)
            .execute(
                onAccepted = { publication?.accepted(it.objective, it.version) },
                sources = QuadraticSourceArms(sourceArms, params.strategy.backtrack.decisionLimit, ::pointCompletion),
            ) { spec, slot, scope, read ->
                val strategy = spec.strategy
                val controls = params.copy(maximumWork = null, cancellation = scope.polynomial,
                    strategy = strategyOf(slot))
                val worker = slot.own(
                    NonlinearRealWorkerAdapter.Quadratic(
                        request,
                        model,
                        objective,
                        sense,
                        controls,
                        scope,
                        strategy.engine,
                        tuning,
                    ),
                )
                worker.readIncumbent = read
                worker.worker(
                    strategy,
                    plan,
                    armId = spec.armId,
                    labelOverride = if (spec.lsArm != null) spec.label else null,
                    lsArm = spec.lsArm,
                )
            }
    }

    private fun strategyOf(slot: PortfolioWorkerSlot): PolynomialStrategyParams = params.strategy.copy(
        backtrack = slot.backtrack(params.strategy.backtrack),
        localSearch = slot.localSearch(params.strategy.localSearch),
    )

    // Extends the points of a source arm to samples in the coordinates this route publishes.
    private fun pointCompletion(slot: PortfolioWorkerSlot, scope: QuadraticNativeScope): SourcePointCompletion {
        val stop = scope.polynomial or slot.cancellation
        val completion = polynomialPointCompletion(stop) { onWork ->
            val invocation = model.service.invocation(QfNraParams(
                stop.countingAdmitted(onWork), maximumWork = null, polynomialLimits = params.polynomialLimits,
                bnbTuning = tuning.bnb, lpEngineTuning = tuning.lpEngine,
            ))
            slot.own(AutoCloseable {
                scope.observe(invocation.stats)
                invocation.lastUnknown?.resource?.let(scope::decline)
                invocation.close()
            })
            val binding = EngineInvocation(
                request.preparedPlan.withoutObjective(), ModelIdentity.of(model.source),
            )
            NonlinearRealWorkerAdapter.Polynomial(model, invocation, strategyOf(slot), binding, stop, tuning)
        }
        return if (request.sharedModel != null) completion else CapturedCompletion(completion)
    }

    private inner class CapturedCompletion(private val completion: SourcePointCompletion) :
        SourcePointCompletion by completion {
        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion =
            when (val result = completion.complete(point, stop)) {
                is SourceCompletion.Completed -> SourceCompletion.Completed(request.capture(result.sample))
                SourceCompletion.Stopped, SourceCompletion.Withheld -> result
            }
    }
}
