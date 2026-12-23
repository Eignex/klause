package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

/** Finite strategy controls for polynomial satisfaction and finite-objective optimization. */
data class PolynomialStrategyParams(
    /** Complete finite traversal parameters; theory components are supplied by the pipeline. */
    val backtrack: BacktrackParams = BacktrackParams(),
    /** Finite heuristic walk parameters. Continuous completion is owned by the pipeline. */
    val localSearch: LocalSearchParams = LocalSearchParams(),
    /** Common finite pins captured for this invocation. */
    val assumptions: Assumptions = Assumptions.None,
    /** ALNS destroy/repair iteration cap; the maximum leaves it unlimited. */
    val alnsIterations: Int = Int.MAX_VALUE,
) {
    init {
        require(alnsIterations >= 0)
    }
}

internal class PolynomialStrategyAdapters(
    private val plan: PreparedSourcePlan,
    private val model: SharedPolynomialModel,
    private val scope: PolynomialInvocationScope,
    private val params: PolynomialStrategyParams,
    private val cancellation: ExecutionControl,
    private val parallelism: Int,
) {
    fun solve(engine: FiniteEngine): SolveResult = if (usesPortfolio(engine)) {
        portfolio(engine).use { it.solve(cancellation) }
    } else standalone(engine) { it.solve(engine) }

    fun minimize(objective: LinearObjective, engine: FiniteEngine): MinimizeResult =
        if (usesPortfolio(engine)) {
            portfolio(engine, objective).use { it.minimize(cancellation) }
        } else standalone(engine, objective) { it.minimize(objective, engine) }

    private fun usesPortfolio(engine: FiniteEngine): Boolean = engine == FiniteEngine.MIXED ||
        (engine != FiniteEngine.FIXED && parallelism > 1)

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
            val worker = NonlinearRealWorkerAdapter.Polynomial(
                model,
                scope.worker(slot),
                params,
                binding,
                scope.workerCancellation(slot),
            )
            action(worker)
        }
    }

    private fun workerParams(slot: PortfolioWorkerSlot): PolynomialStrategyParams = params.copy(
        backtrack = slot.backtrack(params.backtrack),
        localSearch = slot.localSearch(params.localSearch),
    )

    private fun hasFreeDiscreteVars(): Boolean {
        if (model.finite.numBoolVars == 0 && model.finite.numIntVars == 0) return false
        val conditioned = if (cancellation()) {
            null
        } else {
            val baked = plan.finiteFactorProjections?.let { selected ->
                model.finite.bake(selected.forEngineView(model.finite), cancellation)
            } ?: model.finite.bake(cancellation)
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
        val admitted = plan.capabilities.admission(engine, operation).arms
        // Heuristic arms only explore the finite projection; without free discrete variables they repeat
        // the complete arm's single polynomial check without resumable progress.
        val selected = if (engine == FiniteEngine.MIXED &&
            ExecutionStrategy.COMPLETE in admitted &&
            !hasFreeDiscreteVars()
        ) {
            listOf(ExecutionStrategy.COMPLETE)
        } else {
            admitted
        }
        val factories = selected.map { strategy ->
            val arm = when (strategy) {
                ExecutionStrategy.COMPLETE -> 0
                ExecutionStrategy.LOCAL_SEARCH -> 1
                ExecutionStrategy.ALNS -> 2
                ExecutionStrategy.MIXED -> error("admission supplies participating arms")
            }
            val family = NonlinearRealWorkerAdapter.armFamily(arm)
            val executionAssumptions = if (arm == 0) {
                params.backtrack.withAssumptions(params.assumptions).assumptions
            } else params.localSearch.withAssumptions(params.assumptions).assumptions
            val workerBinding = EngineInvocation(plan, identity, objective, params.assumptions, executionAssumptions)
            PortfolioArmFactory(plan, arm, family, binding = {
                SourceWorkerBinding(workerBinding, provesResults = it.permitsSourceProofs)
            }) { slot ->
                val controls = workerParams(slot)
                NonlinearRealWorkerAdapter.Polynomial(model, scope.worker(slot), controls, workerBinding,
                    scope.workerCancellation(slot)).worker(arm, objective, slot)
            }
        }
        val complete = engine == FiniteEngine.BACKTRACK
        val seed = if (complete) params.backtrack.randomSeed else params.localSearch.randomSeed
        val budget = when (engine) {
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.localSearch.nodeBudget
            else -> params.backtrack.nodeBudget ?: params.localSearch.nodeBudget
        }
        return PortfolioInvocation(plan, factories,
            PortfolioInvocationControls(parallelism = parallelism,
                seed = seed ?: 0, cancellation = cancellation,
                nodeBudget = budget, reseedStaleThreshold = 0),
            PortfolioEvidence(identity, polynomialWitnessVerifier(binding, cancellation))
                .bindInvocation(binding, cancellation), objective)
    }
}
