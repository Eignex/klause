package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.completeShares
import com.eignex.klause.portfolio.family
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryRequest
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.kumulant.core.Concurrency

internal class TranscendentalPortfolioInvocation(
    private val request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams,
    private val engine: FiniteEngine,
    private val cores: Int,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val params = params.copy(
        realLower = params.realLower.toMap(),
        realUpper = params.realUpper.toMap(),
        strictRealLower = params.strictRealLower.toSet(),
        strictRealUpper = params.strictRealUpper.toSet(),
    )

    fun execute(): TranscendentalTheoryExecution {
        val plan = request.preparedPlan
        val completion = (plan.execution as? PreparedExecution.Transcendental)?.completion
        val identity = ModelIdentity.of(request.problem)
        val backend = when (engine) {
            FiniteEngine.BACKTRACK -> params.strategy.backtrack.assumptions
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.strategy.localSearch.assumptions
            else -> Assumptions.None
        }
        val assumptions = backend.mergedWith(params.strategy.assumptions)
        val binding = EngineInvocation(plan, identity, sourceAssumptions = assumptions)
        val scope = ArithmeticBudget(
            params.timeout.withAccounting(params.cancellation) or params.cancellation,
            params.maximumWork,
            if (cores > 1) Concurrency.Relaxed else Concurrency.None,
        )
        val workers = ArrayList<TranscendentalWorkerAdapter>()
        val factories = plan.capabilities.admission(engine).portfolioArms(engine).map { strategy ->
            PortfolioArmFactory(plan, strategy.arm, strategy.family, binding = {
                SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs)
            }) { slot ->
                val strategyParams = params.strategy
                val controls = params.copy(
                    maximumWork = params.maximumWork?.let(slot::nativeAllowance),
                    cancellation = scope,
                    nodeBudget = slot.nodeBudget,
                    strategy = strategyParams.copy(
                        assumptions = binding.assumptions,
                        backtrack = slot.backtrack(strategyParams.backtrack).copy(
                            assumptions = Assumptions.None,
                            maxInstructions = strategyParams.backtrack.maxInstructions?.let(slot::nativeAllowance),
                        ),
                        localSearch = slot.localSearch(strategyParams.localSearch).copy(assumptions = Assumptions.None),
                        alnsIterations = slot.heuristicAllowance(strategyParams.alnsIterations.toLong()).toInt(),
                    ),
                )
                val adapter = slot.own(TranscendentalWorkerAdapter(
                    completion?.problem ?: request.problem,
                    controls, strategy.engine, binding, completion, tuning,
                ))
                workers += adapter
                adapter.worker(strategy, slot)
            }
        }
        val budget = params.nodeBudget ?: params.strategy.backtrack.nodeBudget ?: params.strategy.localSearch.nodeBudget
        val seed = if (engine == FiniteEngine.BACKTRACK) {
            params.strategy.backtrack.randomSeed
        } else {
            params.strategy.localSearch.randomSeed
        }
        val invocation = PortfolioInvocation(
            plan,
            factories,
            PortfolioInvocationControls(
                parallelism = cores,
                seed = seed ?: 0,
                cancellation = scope,
                nodeBudget = budget,
                reseedStaleThreshold = 0,
            ),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, scope))
                .bindInvocation(binding, scope),
        ) { PortfolioInvocationPolicy(shares = completeShares(it, 0.75)) }
        val result = invocation.use { it.solve(scope) }
        val published = when (result) {
            is SolveResult.Sat -> OpenTheoryResult.Sat(TranscendentalAssignment(result.assignment), result.stats)

            is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)

            is SolveResult.Unknown -> OpenTheoryResult.Unknown(
                when {
                    params.timeout() -> TerminationReason.Timeout

                    params.cancellation() -> TerminationReason.Cancelled

                    (engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.MIXED) &&
                        params.strategy.backtrack.cancellation() -> TerminationReason.Cancelled

                    engine in setOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED) &&
                        params.strategy.localSearch.cancellation() -> TerminationReason.Cancelled

                    else -> TerminationReason.BudgetExhausted
                },
                result.stats,
            )
        }
        return TranscendentalTheoryExecution(published, scope.spent, workers.any { it.representationDeclined })
    }
}
