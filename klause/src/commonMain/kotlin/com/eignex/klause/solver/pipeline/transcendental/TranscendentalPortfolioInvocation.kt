package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.localsearch.LocalSearchTuning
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
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCreditPool
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.reserveWork
import com.eignex.kumulant.core.Concurrency

internal class TranscendentalPortfolioInvocation(
    private val request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams,
    private val engine: FiniteEngine,
    private val cores: Int,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
        val scope = TranscendentalNativeScope(params, cores)
        val workers = ArrayList<TranscendentalWorkerAdapter>()
        val factories = plan.capabilities.admission(engine).portfolioArms(engine).map { strategy ->
            PortfolioArmFactory(plan, strategy.arm, strategy.family, binding = {
                SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs)
            }) { slot ->
                val strategyParams = params.strategy
                val controls = params.copy(
                    maximumWork = params.maximumWork?.let(slot::nativeAllowance),
                    cancellation = scope.cancellation,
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
                    controls, strategy.engine, binding, completion, bnbTuning, localSearchTuning,
                    backtrackTuning, lpEngineTuning,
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
                cancellation = scope.cancellation,
                nodeBudget = budget,
                reseedStaleThreshold = 0,
            ),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, scope.cancellation))
                .bindInvocation(binding, scope.cancellation),
        ) { PortfolioInvocationPolicy(shares = completeShares(it, 0.75)) }
        val result = invocation.use { it.solve(scope.cancellation) }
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
        return TranscendentalTheoryExecution(published, scope.work, workers.any { it.representationDeclined })
    }
}

private class TranscendentalNativeScope(private val params: TranscendentalTheoryParams, cores: Int) {
    private val pool = WorkCreditPool(params.maximumWork, if (cores > 1) Concurrency.Relaxed else Concurrency.None)
    private val external = params.timeout.withAccounting(params.cancellation) or params.cancellation
    val work: Long get() = pool.spent
    private val meter = WorkMeter { units ->
        require(units >= 0)
        pool.debit(units)
        external.charge(units)
    }
    val cancellation: ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = external() || params.maximumWork?.let { work >= it } == true
        override fun deadline() = external.deadline()
        override val accounting: WorkMeter get() = meter
        override val admission: ArithmeticWorkSource get() {
            val parentAccounting = external.admission
            val parentMeter = external.accounting
            return object : ArithmeticWorkSource {
                override val quotaOwner get() = parentAccounting?.quotaOwner
                override val quotaRemaining get() = parentAccounting?.quotaRemaining
                override val quotaAvailable get() = parentAccounting?.quotaAvailable
                override val exhausted get() = pool.exhausted || parentAccounting?.exhausted == true
                override fun reserve(maximum: Int): WorkReservation? = reserveWork(
                    maximum,
                    listOf(pool),
                    parentAccounting,
                ) { if (parentAccounting?.metered != true) parentMeter?.charge(it.toLong()) }
            }
        }
    }
}
