package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.execution.sourceArmFactories
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope

internal class NonlinearIntegerPortfolio(
    private val request: NonlinearIntegerTheoryRequest,
    private val params: NonlinearIntegerTheoryParams,
    private val cores: Int,
    private val engine: FiniteEngine = FiniteEngine.MIXED,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val sourceArms: List<SourceSolveArm> = emptyList(),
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
        fun quota(slot: PortfolioWorkerSlot): QuadraticNativeScope =
            scope.worker(slot.index, polynomial.maximumWork?.let(slot::nativeAllowance))
        fun opened(
            slot: PortfolioWorkerSlot,
            engine: FiniteEngine,
            lanes: ExecutionScope?,
        ): NonlinearIntegerInvocation {
            val native = quota(slot)
            val strategyParams = polynomial.strategy
            val controls = params.copy(
                polynomial = polynomial.copy(cancellation = native.polynomial, maximumWork = null,
                    strategy = strategyParams.copy(backtrack = slot.backtrack(strategyParams.backtrack),
                        localSearch = slot.localSearch(strategyParams.localSearch))),
                maximumCandidates = slot.nativeAllowance(params.maximumCandidates),
                maximumMoves = slot.heuristicAllowance(params.maximumMoves), nodeBudget = slot.nodeBudget,
            )
            return NonlinearIntegerInvocation(request, controls, engine, binding, tuning, lanes).also { worker ->
                slot.own(AutoCloseable { native.observe(worker.nativeStats) })
            }
        }
        // Local search finds witnesses that branching over the real relaxation reaches late or never.
        val engines = plan.capabilities.admission(engine).portfolioArms(engine).map { strategy ->
            val proves = strategy == ExecutionStrategy.COMPLETE
            val descriptor = PortfolioWorkerDescriptor(
                label = "${strategy.labelPrefix}+exact-nia",
                armId = strategy.arm,
                family = strategy.family,
                withInstructions = !proves,
                permitsSourceProofs = proves,
                evidenceModel = identity,
                executionAssumptions = binding.assumptions,
            )
            PortfolioArmFactory(
                plan,
                strategy.arm,
                strategy.family,
                binding = { SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs) },
                descriptor = descriptor,
            ) { slot ->
                val worker = opened(slot, strategy.engine, execution)
                workers += worker
                worker.worker(strategy, slot)
            }
        }
        // Behind the engines, whose seeds follow their places.
        val sources = sourceArmFactories(sourceArms, engines.maxOf { it.armId } + 1, binding, params = { slot ->
            TheoryParams(
                maxDecisions = slot.nativeAllowance(
                    minOf(params.maximumCandidates, polynomial.strategy.backtrack.decisionLimit)),
                nodeBudget = slot.nodeBudget,
                randomSeed = slot.seed,
                cancellation = quota(slot).polynomial or slot.cancellation,
            )
        }) { slot, _ -> opened(slot, FiniteEngine.BACKTRACK, lanes = null).pointCompletion() }
        val factories = engines + sources
        val strategy = polynomial.strategy
        val seed = if (engine == FiniteEngine.BACKTRACK) strategy.backtrack.randomSeed
        else strategy.localSearch.randomSeed
        val budget = params.nodeBudget ?: strategy.nodeBudget(engine)
        val profile = ProblemProfile(ProblemClass.Open, optimizing = false, wide = true, scheduling = false)
        val invocation = PortfolioInvocation(plan, factories,
            // The complete arm splits its own frontier. Extra seats would repeat its root.
            PortfolioInvocationControls(
                parallelism = if (execution == null) cores else minOf(cores, factories.size),
                executionScope = execution,
                seed = seed ?: 1L, cancellation = scope.polynomial,
                nodeBudget = budget, reseedStaleThreshold = 0),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, scope.polynomial))
                .bindInvocation(binding, scope.polynomial)) {
            routePortfolioPolicy(it, profile, leadWithComplete = true)
        }
        val result = invocation.use { it.solve(scope.polynomial) }
        val published = result.openResult(::nonlinearIntegerAssignment) { reason ->
            if (polynomial.timeout()) TerminationReason.Timeout
            else if (polynomial.cancellation()) TerminationReason.Cancelled else reason
        }
        return PolynomialTheoryExecution(published, scope.polynomialStats, workers.firstNotNullOfOrNull { it.resource })
    }
}
