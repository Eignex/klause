package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryRequest
import com.eignex.klause.solver.pipeline.polynomial.expandStrategyArms
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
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
        val binding = EngineInvocation(plan, identity, sourceAssumptions = params.strategy.assumptions(engine))
        val scope = ArithmeticBudget(
            params.timeout.withAccounting(params.cancellation) or params.cancellation,
            params.maximumWork,
            if (cores > 1) Concurrency.Relaxed else Concurrency.None,
        )
        val workers = ArrayList<TranscendentalWorkerAdapter>()
        val lsArms = LocalSearchCatalog.compatibleArms(
            LocalSearchCatalog.nonlinearArms(Kind.CSP),
            hasRealColumns = completion == null,
            linearObjective = true,
        )
        val armSpecs = expandStrategyArms(
            plan.capabilities.admission(engine).portfolioArms(engine),
            cores,
            "exact-transcendental",
            lsArms,
        )
        val factories = armSpecs.map { spec ->
            val strategy = spec.strategy
            val proves = strategy == ExecutionStrategy.COMPLETE
            val descriptor = PortfolioWorkerDescriptor(
                label = spec.label,
                armId = spec.armId,
                family = strategy.family,
                withInstructions = !proves,
                permitsSourceProofs = proves,
                evidenceModel = identity,
                executionAssumptions = binding.assumptions,
            )
            PortfolioArmFactory(
                plan,
                spec.armId,
                strategy.family,
                binding = { SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs) },
                descriptor = descriptor,
            ) { slot ->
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
                adapter.worker(strategy, slot, spec.armId, spec.label, spec.lsArm)
            }
        }
        val budget = params.nodeBudget ?: params.strategy.nodeBudget
        val seed = if (engine == FiniteEngine.BACKTRACK) {
            params.strategy.backtrack.randomSeed
        } else {
            params.strategy.localSearch.randomSeed
        }
        val profile = ProblemProfile(ProblemClass.Open, optimizing = false, wide = true, scheduling = false)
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
        ) { routePortfolioPolicy(it, profile, leadWithComplete = true) }
        val result = invocation.use { it.solve(scope) }
        val published = result.openResult(::TranscendentalAssignment) {
            when {
                params.timeout() -> TerminationReason.Timeout

                params.cancellation() -> TerminationReason.Cancelled

                !engine.isWitnessOnly &&
                    params.strategy.backtrack.cancellation() -> TerminationReason.Cancelled

                engine.usesLocalSearch &&
                    params.strategy.localSearch.cancellation() -> TerminationReason.Cancelled

                else -> TerminationReason.BudgetExhausted
            }
        }
        return TranscendentalTheoryExecution(published, scope.spent, workers.any { it.representationDeclined })
    }
}
