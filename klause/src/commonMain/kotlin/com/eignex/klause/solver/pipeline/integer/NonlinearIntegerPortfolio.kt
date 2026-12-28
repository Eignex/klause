package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.lp.engine.LpEngineTuning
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
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope

internal class NonlinearIntegerPortfolio(
    private val request: NonlinearIntegerTheoryRequest,
    private val params: NonlinearIntegerTheoryParams,
    private val cores: Int,
    private val engine: FiniteEngine = FiniteEngine.MIXED,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    fun execute(execution: ExecutionScope? = null): PolynomialTheoryExecution {
        val plan = request.preparedPlan
        if (!plan.capabilities.admission(engine).runnable) return PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY), PolynomialTheoryStats())
        val polynomial = params.polynomial
        val lifetime = if (execution == null) polynomial else polynomial.copy(
            cancellation = polynomial.cancellation or ExecutionControl { execution.isCancelled },
        )
        val scope = QuadraticNativeScope(lifetime, concurrent = cores > 1)
        val identity = ModelIdentity.of(request.problem)
        val binding = EngineInvocation(plan, identity, sourceAssumptions = polynomial.strategy.assumptions)
        val workers = ArrayList<NonlinearIntegerInvocation>()
        val controls = polynomial.strategy
        val budget = params.nodeBudget ?: when (engine) {
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> controls.localSearch.nodeBudget
            else -> controls.backtrack.nodeBudget ?: controls.localSearch.nodeBudget
        }
        val arms = plan.capabilities.admission(engine).arms
        val neighborhoods = if (execution != null && ExecutionStrategy.COMPLETE in arms) {
            budget?.neighborhoodShare()
        } else budget
        // Integer neighborhoods find witnesses that branching over the real relaxation reaches late or never.
        val factories = arms.map { strategy ->
            PortfolioArmFactory(plan, strategy.arm, strategy.family, binding = {
                SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs)
            }) { slot ->
                val native = scope.worker(slot.index, polynomial.maximumWork?.let(slot::nativeAllowance))
                val strategyParams = polynomial.strategy
                val allowance = if (strategy == ExecutionStrategy.COMPLETE) slot.nodeBudget else neighborhoods
                val workerParams = params.copy(
                    polynomial = polynomial.copy(cancellation = native.polynomial, maximumWork = null,
                        strategy = strategyParams.copy(
                            backtrack = slot.backtrack(strategyParams.backtrack).copy(nodeBudget = allowance),
                            localSearch = slot.localSearch(strategyParams.localSearch).copy(nodeBudget = allowance),
                        )),
                    maximumCandidates = slot.nativeAllowance(params.maximumCandidates),
                    maximumMoves = slot.heuristicAllowance(params.maximumMoves), nodeBudget = allowance,
                )
                val worker = NonlinearIntegerInvocation(
                    request, workerParams, strategy.engine, binding, bnbTuning, lpEngineTuning, execution,
                )
                workers += worker
                slot.own(AutoCloseable { native.observe(worker.nativeStats) })
                worker.worker(strategy, slot)
            }
        }
        val seed = if (engine == FiniteEngine.BACKTRACK) controls.backtrack.randomSeed
        else controls.localSearch.randomSeed
        val invocation = PortfolioInvocation(plan, factories,
            // The complete arm splits its own frontier. Extra seats would repeat its root.
            PortfolioInvocationControls(
                parallelism = if (execution == null) cores else minOf(cores, factories.size),
                executionScope = execution,
                seed = seed ?: 1L, cancellation = scope.polynomial,
                nodeBudget = budget, reseedStaleThreshold = 0),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, scope.polynomial))
                .bindInvocation(binding, scope.polynomial)) {
            PortfolioInvocationPolicy(shares = completeShares(it, INTEGER_COMPLETE_SHARE))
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

// Match the existing 3:1 scheduling shares. Both neighborhoods charge one child, so
// adding a worker cannot multiply their allowance. Complete search can use any remainder.
internal fun NodeBudget.neighborhoodShare(): NodeBudget = trackedChild(decisionsLeft() / NEIGHBORHOOD_BUDGET_DIVISOR)
