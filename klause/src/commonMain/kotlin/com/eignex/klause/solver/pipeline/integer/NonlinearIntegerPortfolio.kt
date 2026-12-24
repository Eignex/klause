package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.pipeline.polynomial.NonlinearRealWorkerAdapter
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.stats.SolveStats

internal class NonlinearIntegerPortfolio(
    private val request: NonlinearIntegerTheoryRequest,
    private val params: NonlinearIntegerTheoryParams,
    private val cores: Int,
    private val engine: FiniteEngine = FiniteEngine.MIXED,
) {
    fun execute(): PolynomialTheoryExecution {
        val plan = request.preparedPlan
        if (!plan.capabilities.admission(engine).runnable) return PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY), PolynomialTheoryStats())
        val polynomial = params.polynomial
        val scope = QuadraticNativeScope(polynomial, concurrent = cores > 1)
        val identity = ModelIdentity.of(request.problem)
        val binding = EngineInvocation(plan, identity, sourceAssumptions = polynomial.strategy.assumptions)
        val workers = ArrayList<NonlinearIntegerInvocation>()
        val factories = plan.capabilities.admission(engine).portfolioArms(engine).map { strategy ->
            val arm = strategy.arm
            val family = NonlinearRealWorkerAdapter.armFamily(arm)
            PortfolioArmFactory(plan, arm, family, binding = {
                SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs)
            }) { slot ->
                val native = scope.worker(slot.index, polynomial.maximumWork?.let(slot::nativeAllowance))
                val strategy = polynomial.strategy
                val controls = params.copy(
                    polynomial = polynomial.copy(cancellation = native.polynomial, maximumWork = null,
                        strategy = strategy.copy(backtrack = slot.backtrack(strategy.backtrack),
                            localSearch = slot.localSearch(strategy.localSearch))),
                    maximumCandidates = slot.nativeAllowance(params.maximumCandidates),
                    maximumMoves = slot.heuristicAllowance(params.maximumMoves), nodeBudget = slot.nodeBudget,
                )
                val selected = when (arm) {
                    0 -> FiniteEngine.BACKTRACK
                    1 -> FiniteEngine.LOCAL_SEARCH
                    else -> FiniteEngine.ALNS
                }
                val worker = NonlinearIntegerInvocation(request, controls, selected, binding)
                workers += worker
                slot.own(AutoCloseable { native.observe(worker.nativeStats) })
                worker.worker(arm, slot)
            }
        }
        val strategy = polynomial.strategy
        val seed = if (engine == FiniteEngine.BACKTRACK) strategy.backtrack.randomSeed
        else strategy.localSearch.randomSeed
        val budget = params.nodeBudget ?: when (engine) {
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> strategy.localSearch.nodeBudget
            else -> strategy.backtrack.nodeBudget ?: strategy.localSearch.nodeBudget
        }
        val invocation = PortfolioInvocation(plan, factories,
            PortfolioInvocationControls(parallelism = cores,
                seed = seed ?: 1L, cancellation = scope.polynomial,
                nodeBudget = budget, reseedStaleThreshold = 0),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, scope.polynomial))
                .bindInvocation(binding, scope.polynomial)) { materialized ->
            val complete = materialized.indices.filter { materialized[it].family == ArmFamily.Backtrack }
            PortfolioInvocationPolicy(shares = DoubleArray(materialized.size) {
                if (it in complete) 0.75 / complete.size else 0.0
            })
        }
        val result = invocation.use { it.solve(scope.polynomial) }
        val published = when (result) {
            is SolveResult.Sat -> OpenTheoryResult.Sat(nonlinearIntegerAssignment(result.assignment), result.stats)
            is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)
            is SolveResult.Unknown -> OpenTheoryResult.Unknown(if (polynomial.timeout()) TerminationReason.Timeout
            else if (polynomial.cancellation()) TerminationReason.Cancelled else result.reason, result.stats)
        }
        return PolynomialTheoryExecution(published, scope.polynomialStats, workers.firstNotNullOfOrNull { it.resource })
    }
}
