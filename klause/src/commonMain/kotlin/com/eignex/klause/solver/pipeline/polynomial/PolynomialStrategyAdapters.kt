package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationResources
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.portfolio.strategyArmFactory
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.execution.sourceArmFactories
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

@Suppress("LongParameterList")
internal class PolynomialStrategyAdapters(
    private val plan: PreparedSourcePlan,
    private val model: SharedPolynomialModel,
    private val scope: PolynomialInvocationScope,
    private val params: PolynomialStrategyParams,
    private val cancellation: ExecutionControl,
    private val parallelism: Int,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val sourceArms: List<SourceSolveArm> = emptyList(),
) {
    fun solve(engine: FiniteEngine): SolveResult = if (usesPortfolio(engine)) {
        portfolio(engine).use { it.solve(cancellation) }
    } else standalone(engine) { it.solve(engine) }

    fun minimize(objective: LinearObjective, engine: FiniteEngine): MinimizeResult =
        if (usesPortfolio(engine)) {
            portfolio(engine, objective).use { it.minimize(cancellation) }
        } else standalone(engine, objective) { it.minimize(objective, engine) }

    private fun usesPortfolio(engine: FiniteEngine): Boolean = engine == FiniteEngine.MIXED ||
        (engine != FiniteEngine.FIXED && parallelism > 1) || sourceArms.isNotEmpty()

    private fun <T> standalone(
        engine: FiniteEngine,
        objective: LinearObjective? = null,
        action: (NonlinearRealWorkerAdapter.Polynomial) -> T,
    ): T {
        val complete = engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.FIXED
        val budget = if (complete) params.backtrack.nodeBudget else params.localSearch.nodeBudget
        return PortfolioInvocationResources(1, 1, params.localSearch.randomSeed ?: 0,
            cancellation, budget, if (complete) setOf(0) else emptySet()).use { resources ->
            val slot = resources.slots.single()
            val execution = if (complete) params.backtrack.withAssumptions(params.assumptions).assumptions
            else params.localSearch.withAssumptions(params.assumptions).assumptions
            val binding = EngineInvocation(plan, ModelIdentity.of(model.source, objective), objective,
                params.assumptions, execution)
            action(adapter(slot, params, binding))
        }
    }

    private fun adapter(
        slot: PortfolioWorkerSlot,
        controls: PolynomialStrategyParams,
        binding: EngineInvocation,
        onWork: ((Long) -> Unit)? = null,
    ) = NonlinearRealWorkerAdapter.Polynomial(
        model, scope.worker(slot, onWork), controls, binding, scope.workerCancellation(slot),
        tuning,
    )

    // The searches the source brings itself, with the ids from [first] on, behind the engines, whose seeds follow
    // their places.
    fun sourceFactories(first: Int, binding: EngineInvocation): List<PortfolioArmFactory> =
        sourceArmFactories(sourceArms, first, binding, ::sourceArmParams) { slot, limits ->
            polynomialPointCompletion(limits.cancellation) { onWork ->
                adapter(slot, workerParams(slot), binding, onWork)
            }
        }

    private fun sourceArmParams(slot: PortfolioWorkerSlot): TheoryParams = TheoryParams(
        maxDecisions = slot.nativeAllowance(params.backtrack.decisionLimit),
        nodeBudget = slot.nodeBudget,
        randomSeed = slot.seed,
        cancellation = scope.workerCancellation(slot),
    )

    private fun workerParams(slot: PortfolioWorkerSlot): PolynomialStrategyParams = params.copy(
        backtrack = slot.backtrack(params.backtrack),
        localSearch = slot.localSearch(params.localSearch),
    )

    private fun hasFreeDiscreteVars(): Boolean {
        if (model.finite.numBoolVars == 0 && model.finite.numIntVars == 0) return false
        val conditioned = if (cancellation()) {
            null
        } else {
            val baked = NonlinearRealWorkerAdapter.bakeFinite(plan, model.finite, cancellation)
            if (params.assumptions.isEmpty && params.assumptions.deductions.isEmpty) {
                baked
            } else {
                try {
                    baked.conditionedRoot(params.assumptions, cancellation)
                } catch (_: CancellationException) {
                    null
                }
            }
        }
        val root = conditioned?.baked as? PropagationResult.Implied
        return conditioned == null || (
            root != null && (
                conditioned.rootIntDomainsInPlace.any { it.min != it.max } ||
                    (0 until conditioned.numBoolVars).any { root.boolValueOrNull(it) == null }
                )
            )
    }

    private fun portfolio(engine: FiniteEngine, objective: LinearObjective? = null): PortfolioInvocation {
        val identity = ModelIdentity.of(model.source, objective)
        val binding = EngineInvocation(plan, identity, objective, sourceAssumptions = params.assumptions)
        val operation = if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        val admission = plan.capabilities.admission(engine, operation)
        val hasFreeReals = (0 until model.source.numRealVars).any {
            model.source.realLower[it] < model.source.realUpper[it]
        }
        // Without any free discrete or continuous variables, heuristic arms have no coordinates to search.
        val selected = if (engine == FiniteEngine.MIXED &&
            ExecutionStrategy.COMPLETE in admission.arms &&
            !hasFreeDiscreteVars() &&
            !hasFreeReals
        ) {
            listOf(ExecutionStrategy.COMPLETE)
        } else admission.portfolioArms(engine)
        val profile = problemProfileOf(model.source, optimizing = objective != null)
        val kind = if (objective != null) Kind.COP else Kind.CSP
        val pureRealGuide = model.finite.numBoolVars == 0 && model.finite.numIntVars == 0 && objective == null
        val lsArms = LocalSearchCatalog.compatibleArms(
            if (pureRealGuide) LocalSearchCatalog.nonlinearArms(kind) else LocalSearchCatalog.rankedArms(kind, profile),
            hasRealColumns = pureRealGuide,
            linearObjective = true,
        )
        val armSpecs = expandStrategyArms(selected, parallelism, "exact-nra", lsArms)
        val factories = armSpecs.map { spec ->
            val strategy = spec.strategy
            val executionAssumptions = if (strategy == ExecutionStrategy.COMPLETE) {
                params.backtrack.withAssumptions(params.assumptions).assumptions
            } else params.localSearch.withAssumptions(params.assumptions).assumptions
            val workerBinding = EngineInvocation(plan, identity, objective, params.assumptions, executionAssumptions)
            strategyArmFactory(
                plan, strategy, route = "exact-nra", identity, executionAssumptions,
                binding = { SourceWorkerBinding(workerBinding, provesResults = it) },
                startAfterIncumbent = engine == FiniteEngine.MIXED && strategy == ExecutionStrategy.ALNS,
                armId = spec.armId,
                label = spec.label,
            ) { slot ->
                adapter(slot, workerParams(slot), workerBinding)
                    .worker(strategy, objective, slot, spec.armId, spec.label, spec.lsArm)
            }
        }
        val sources = if (objective == null) sourceFactories(armSpecs.maxOf { it.armId } + 1, binding) else emptyList()
        val complete = engine == FiniteEngine.BACKTRACK
        val seed = if (complete) params.backtrack.randomSeed else params.localSearch.randomSeed
        val budget = params.nodeBudget(engine)
        return PortfolioInvocation(plan, factories + sources,
            PortfolioInvocationControls(parallelism = parallelism,
                seed = seed ?: 0, cancellation = cancellation,
                nodeBudget = budget, reseedStaleThreshold = 0),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, cancellation))
                .bindInvocation(binding, cancellation), objective) { workers ->
            routePortfolioPolicy(workers, profile, leadWithComplete = objective == null)
        }
    }
}
