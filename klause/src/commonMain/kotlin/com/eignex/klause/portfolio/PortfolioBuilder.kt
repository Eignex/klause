package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.InvariantNetworkPreparation
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SharedRootLpPoint
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.pipeline.ExecutionStrategy
import com.eignex.klause.solver.pipeline.PreparedSourceHints
import com.eignex.klause.solver.pipeline.pipelineConfigError
import com.eignex.klause.solver.pipeline.prepareExecutionPlan
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

/**
 * Builds portfolio worker lists for caller-controlled execution. Each worker is bound to one finite source
 * invocation and its own execution assumptions.
 */
object PortfolioBuilder {
    private val integerRowOptimizationWorkers = setOf(
        BacktrackArm.SatOptimized, BacktrackArm.SelectorSwitch, BacktrackArm.LpDefault,
    )

    /**
     * Composes [scenario] and materialises its arms over [problem], classified as [profile].
     *
     * [objective] is what every optimising worker minimises, null for satisfaction; [lsObjective] is an
     * optional per-move gradient view of it for local-search workers. Workers call [onEvent] concurrently,
     * so it must be thread-safe and cheap.
     */
    fun build(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        objective: LinearObjective? = null,
        lsObjective: IncrementalObjective? = null,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
        profile: ProblemProfile = ProblemProfile.of(problem, scenario.kind == Kind.COP),
    ): List<PortfolioWorker> {
        val binding = runtimeBinding(problem, objective)
        val factories = factories(problem, scenario, objective, lsObjective, definitionalSweep, onEvent, profile)
        return materialize(factories, scenario, binding)
    }

    /**
     * Composes a [scenario] of [Kind.COP] whose workers minimize [objective] by its score. The workers share one
     * guard, so they call it one at a time unless it is a [com.eignex.klause.solver.objective.ConcurrentObjective].
     *
     * The curated pool leaves out the arms that bound, ratchet or steer by a linear row, and an explicit pool that
     * names one is rejected with a [com.eignex.klause.solver.pipeline.PipelineConfigException]. A [LinearObjective],
     * or null for satisfaction, takes the [LinearObjective] overload.
     */
    fun build(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        objective: Objective?,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
        profile: ProblemProfile = ProblemProfile.of(problem, scenario.kind == Kind.COP),
    ): List<PortfolioWorker> {
        val linear = objective as? LinearObjective
        if (objective == null || linear != null) {
            return build(problem, scenario, linear, null, definitionalSweep, onEvent, profile)
        }
        require(scenario.kind == Kind.COP) { "a scenario of Kind.CSP has no objective to minimize" }
        val scorer = ObjectiveScorer.of(objective)
        val binding = runtimeBinding(problem, scorer.objective)
        val factories = factories(
            problem, scenario, null, null, definitionalSweep, onEvent, profile, false, scorer = scorer,
        )
        return materialize(factories, scenario, binding)
    }

    private fun materialize(
        factories: List<FinitePortfolioFactory>,
        scenario: PortfolioScenario,
        binding: EngineInvocation,
    ): List<PortfolioWorker> {
        val count = maxOf(factories.size, scenario.cores)
        val quotas = if (scenario.cores > 1) scenario.nodeBudget?.quotas(count) else null
        return materializeBound(count, binding) { index ->
            factories[index % factories.size].materialize(
                index,
                scenario.seed,
                quotas?.get(index) ?: scenario.nodeBudget,
            )
        }
    }

    internal fun factories(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        profile: ProblemProfile,
    ): List<FinitePortfolioFactory> = factories(
        problem,
        scenario,
        objective,
        lsObjective,
        definitionalSweep,
        onEvent,
        profile,
        false,
    )

    internal fun factories(
        problem: BakedProblem,
        scenario: PortfolioScenario,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        profile: ProblemProfile,
        numericalCompletion: Boolean,
        sourceHints: ((Set<ExecutionStrategy>) -> PreparedSourceHints?)? = null,
        onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
        acceptedIncumbents: IncumbentSource<Sample, Double>? = null,
        onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
        onSession: ((String, PropagationSession) -> Unit)? = null,
        onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
        automaticIntegerRows: Boolean = false,
        weightedSource: WeightedClauseSource? = null,
        weightedCancellation: ExecutionControl = ExecutionControl.Never,
        scorer: ObjectiveScorer? = null,
    ): List<FinitePortfolioFactory> {
        val observe: (String, WorkerEligibility) -> Unit = { recipe, eligibility ->
            onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(recipe, eligibility.admitted,
                eligibility.requirements.toString(), eligibility.declines))
        }
        val facts = when {
            scorer != null -> ProblemFacts.ofScored(problem, profile, scenario.lpCeiling, observe)
            weightedSource == null -> ProblemFacts.of(problem, profile, scenario.lpCeiling, objective, observe)
            else -> ProblemFacts.ofWeightedClauses(
                problem, profile, scenario.lpCeiling, weightedSource.numSoftClauses > 0, observe,
            )
        }
        val plan = PortfolioComposition.plan(scenario, facts)
        if (weightedSource == null && scenario.btPool != null &&
            plan.arms.any { it is BacktrackWorkerConfig && it.arm == BacktrackArm.CoreGuided } &&
            (objective == null || !CoreGuidedSearch.admits(problem, objective))
        ) {
            pipelineConfigError(
                "bt-arm: core-guided requires a Boolean or integer objective on a model without real variables. " +
                    "Integer costs require exact feasibility and closed source bounds.",
            )
        }
        val selected = if (automaticIntegerRows) plan.arms.map { config ->
            if (config is BacktrackWorkerConfig && config.arm in integerRowOptimizationWorkers) {
                config.withIntegerRowLearning(scopeFirstRow = config.arm == BacktrackArm.SelectorSwitch)
            } else config
        } else plan.arms
        val residuals = if (scenario.reportLsResiduals) selected.map { it.withLsResiduals() } else selected
        val configs = if (scenario.reportLsPhaseTimes) residuals.map { it.withLsPhaseTimes() } else residuals
        require(!scenario.earlyCoreAdmission || configs.any { it is CoreGuidedWorkerConfig }) {
            "core-early requires a roster that seats an eligible Boolean objective core worker"
        }
        val strategies = configs.mapNotNull { config ->
            when (config) {
                is LocalSearchWorkerConfig -> ExecutionStrategy.LOCAL_SEARCH
                is AlnsWorkerConfig -> ExecutionStrategy.ALNS
                is BacktrackWorkerConfig, is CoreGuidedWorkerConfig -> null
            }
        }.toSet()
        val views = if (strategies.isEmpty() || weightedSource != null) null else sourceHints?.invoke(strategies)
        val selectedSweep = views?.sweep ?: definitionalSweep
        val selectedObjective = views?.objective ?: lsObjective
        val count = maxOf(configs.size, scenario.cores)
        val deferCore = scenario.cores == 1 && scenario.engine == EngineMix.MIXED && scenario.btPool == null
        val clausePeers = (0 until count).count { configs[it % configs.size] is BacktrackWorkerConfig } > 1
        val weighted = weightedSource?.let { source ->
            WeightedClauseWorkers(source, problem, scenario, weightedCancellation) { view ->
                poolsFor(scenario, view.problem, null, view.objective, clausePeers)
            }
        }
        val pools = if (weighted == null) poolsFor(
            scenario,
            problem,
            selectedSweep,
            objective,
            clausePeers = clausePeers,
            acceptedIncumbents = acceptedIncumbents,
            scorer = scorer,
        ) else null
        val identity = weighted?.identity ?: ModelIdentity.of(problem, scorer?.objective ?: objective)
        return configs.mapIndexed { armId, config ->
            val family = when (config) {
                is BacktrackWorkerConfig, is CoreGuidedWorkerConfig -> ArmFamily.Backtrack
                is LocalSearchWorkerConfig -> ArmFamily.LocalSearch
                is AlnsWorkerConfig -> ArmFamily.Lns
            }
            FinitePortfolioFactory(armId, family) { index, seed, budget ->
                val observed = if (config is AlnsWorkerConfig) config.withSharingMemoryBytes(
                    scenario.sharingMemoryBytes,
                ) else config
                val admitted = when {
                    config is CoreGuidedWorkerConfig && deferCore -> when {
                        scenario.diagnosticWorkLimit != null -> config.withWorkLimit(scenario.diagnosticWorkLimit)
                        scenario.reproducible -> config.withWorkLimit(
                            minOf(scenario.maxSliceWork, maxOf(scenario.sliceWork * 4L, 20_000L)),
                        )
                        else -> config.withActiveTimeLimit()
                    }
                    observed is AlnsWorkerConfig && (scenario.diagnosticWorkLimit != null || scenario.reproducible) ->
                        observed.withWorkScheduling()
                    else -> observed
                }
                val completion = if (numericalCompletion) {
                    when (admitted) {
                        is LocalSearchWorkerConfig -> admitted.withNumericalCompletion()
                        is AlnsWorkerConfig -> admitted.withNumericalCompletion()
                        else -> admitted
                    }
                } else {
                    admitted
                }
                val tuned = (budget?.let(completion::withNodeBudget) ?: completion)
                    .withCoreRefinement(scenario.coreRefinement)
                val queried = if (onLpQuery != null && tuned is BacktrackWorkerConfig)
                    tuned.withLpQueryObserver(onLpQuery) else tuned
                val guided = if (onGuidance != null && queried is BacktrackWorkerConfig)
                    queried.withGuidanceObserver(onGuidance) else queried
                val rooted = if (onRootPoint != null && guided is BacktrackWorkerConfig)
                    guided.withRootPointObserver(onRootPoint) else guided
                val bounded = if (onSession != null && rooted is BacktrackWorkerConfig)
                    rooted.withSessionObserver(onSession) else rooted
                val worker = if (weighted != null) {
                    weighted.materialize(bounded, index, armId, seed, scenario.lsLambda, onEvent)
                } else if (scorer != null) {
                    bounded.materializeScored(
                        problem, scorer, index, armId, seed, scenario.lsLambda, selectedSweep, onEvent, pools,
                    )
                } else bounded.materialize(
                    problem, index, armId, seed, scenario.lsLambda, objective, selectedObjective,
                    selectedSweep, onEvent, pools,
                )
                worker.bindEvidence(identity).also {
                    if (weighted != null) it.family = family
                    it.role = plan.seats[armId]
                    it.earlyCoreTrial = config is CoreGuidedWorkerConfig && deferCore && scenario.earlyCoreAdmission
                    it.retainInitialProofCoverage = config is CoreGuidedWorkerConfig && deferCore
                    it.improvementOnly = if (config is CoreGuidedWorkerConfig && deferCore) {
                        !scenario.earlyCoreAdmission
                    } else armId >= plan.firstSolutionCount
                }
                onEvent?.let { observe ->
                    val authority = when {
                        !worker.permitsSourceProofs -> WorkerProofAuthority.WITNESS_ONLY
                        worker.auxiliaryProof || worker.improvementOnly -> WorkerProofAuthority.CONDITIONED_TERMINALS
                        else -> WorkerProofAuthority.CHECKED_TERMINALS
                    }
                    val requirements = WorkerRequirements(WorkerFragment.FINITE,
                        if (family == ArmFamily.Backtrack) WorkerObjectiveView.CANONICAL
                        else WorkerObjectiveView.CANONICAL_WITH_GUIDANCE,
                        authority, facts.construction,
                        sourceMapping = if (weighted != null) {
                            WorkerSourceMapping.CHECKED_RECONSTRUCTION
                        } else WorkerSourceMapping.WORKING_COORDINATES)
                    observe("portfolio", SearchEvent.WorkerAdmission(config.label, true,
                        requirements.toString(), emptyList(), selected = true, role = plan.seats[armId]))
                }
                worker
            }
        }
    }

    /**
     * Materializes the local-search configs in [lsLabels] (`["all"]` selects the whole pool),
     * plus [backtrackWorkers] backtrack arms of [kind]. Bypasses [PortfolioComposition] and
     * cross-arm sharing for per-worker attribution; remaining wiring matches [build].
     */
    fun buildExplicit(
        problem: BakedProblem,
        lsLabels: List<String>,
        backtrackWorkers: Int,
        kind: Kind,
        seed: Long = 0L,
        lsLambda: Double = 1.0,
        objective: LinearObjective? = null,
        lsObjective: IncrementalObjective? = null,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
    ): List<PortfolioWorker> {
        val arms = explicitArms(lsLabels, backtrackWorkers, kind, ProblemFacts.assumed(kind))
        return materializeExplicit(problem, arms, objective) { arm, index ->
            arm.materialize(
                problem, index, index, seed, lsLambda, objective, lsObjective, definitionalSweep, onEvent, null,
            )
        }
    }

    /**
     * As the [LinearObjective] overload, minimizing [objective] by its score. `["all"]` and the backtrack arms leave
     * out the recipes that need a linear objective, and naming one is rejected as in [build].
     */
    fun buildExplicit(
        problem: BakedProblem,
        lsLabels: List<String>,
        backtrackWorkers: Int,
        kind: Kind,
        objective: Objective?,
        seed: Long = 0L,
        lsLambda: Double = 1.0,
        definitionalSweep: DefinitionalSweep? = null,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
    ): List<PortfolioWorker> {
        val linear = objective as? LinearObjective
        if (objective == null || linear != null) {
            return buildExplicit(
                problem, lsLabels, backtrackWorkers, kind, seed, lsLambda, linear,
                definitionalSweep = definitionalSweep, onEvent = onEvent,
            )
        }
        require(kind == Kind.COP) { "a pool of Kind.CSP has no objective to minimize" }
        val scorer = ObjectiveScorer.of(objective)
        val arms = explicitArms(lsLabels, backtrackWorkers, kind, ProblemFacts.assumed(kind, linearObjective = false))
        return materializeExplicit(problem, arms, scorer.objective) { arm, index ->
            arm.materializeScored(problem, scorer, index, index, seed, lsLambda, definitionalSweep, onEvent, null)
        }
    }

    private fun explicitArms(
        lsLabels: List<String>,
        backtrackWorkers: Int,
        kind: Kind,
        facts: ProblemFacts,
    ): List<WorkerConfig> {
        require(backtrackWorkers >= 0) { "backtrackWorkers must be ≥ 0" }
        val labels = if (lsLabels == listOf("all")) LocalSearchCatalog.labels(kind, facts) else lsLabels
        return buildList {
            labels.mapTo(this) { LocalSearchWorkerConfig.byLabel(it) }
            if (backtrackWorkers > 0) addAll(BacktrackWorkerConfig.diverse(kind, backtrackWorkers, facts = facts))
        }
    }

    private fun runtimeBinding(problem: BakedProblem, objective: Objective?): EngineInvocation = EngineInvocation(
        problem.prepareExecutionPlan(objective as? LinearObjective, preferFinite = true),
        ModelIdentity.of(problem, objective),
        objective,
    )

    internal fun bindRuntime(worker: PortfolioWorker, binding: EngineInvocation): PortfolioWorker = worker.bindSource(
        SourceWorkerBinding(
            EngineInvocation(
                binding.preparedPlan,
                binding.model,
                binding.executionObjective,
                executionAssumptions = worker.executionAssumptions ?: Assumptions.None,
            ),
            sharingInvocation = binding,
            provesResults = worker.permitsSourceProofs,
        ),
    )

    // Sharing would confound per-worker attribution. An arm's position is its armId and offsets its seed.
    private fun materializeExplicit(
        problem: BakedProblem,
        arms: List<WorkerConfig>,
        objective: Objective?,
        create: (WorkerConfig, Int) -> PortfolioWorker,
    ): List<PortfolioWorker> {
        val binding = runtimeBinding(problem, objective)
        val workers = materializeBound(arms.size, binding) { i ->
            create(arms[i], i).bindEvidence(ModelIdentity.of(problem, objective))
        }
        check(workers.isNotEmpty()) { "portfolio produced no workers" }
        return workers
    }

    @Suppress("TooGenericExceptionCaught")
    private fun materializeBound(
        count: Int,
        binding: EngineInvocation,
        create: (Int) -> PortfolioWorker,
    ): List<PortfolioWorker> {
        val workers = ArrayList<PortfolioWorker>(count)
        try {
            repeat(count) { index ->
                val worker = create(index)
                workers += worker
                bindRuntime(worker, binding)
            }
            return workers
        } catch (failure: Throwable) {
            for (worker in workers.asReversed()) {
                runCatching { worker.close() }.exceptionOrNull()
                    ?.takeUnless { it === failure }?.let(failure::addSuppressed)
            }
            throw failure
        }
    }

    // The lock is a no-op on one lane, where the clause pool is only cross-segment memory.
    private fun poolsFor(
        scenario: PortfolioScenario,
        problem: BakedProblem,
        definitionalSweep: DefinitionalSweep?,
        objective: LinearObjective?,
        clausePeers: Boolean,
        acceptedIncumbents: IncumbentSource<Sample, Double>? = null,
        scorer: ObjectiveScorer? = null,
    ): SharedPools? {
        if (scenario.engine == EngineMix.LOCAL_SEARCH) return null
        val identity = ModelIdentity.of(problem, scorer?.objective ?: objective)
        val concurrent = scenario.cores != 1
        // A caller's score has no row to bound or cut, and what its searches learn rests on their own incumbents.
        val linear = scorer == null
        val cuts = if (linear && scenario.shareCuts) SharedCutPool(Mutex(concurrent)) else null
        val nativeProjection = PropagationProblem.forNativeWorkers(problem)
        val builtInPropagation = problem.factorProjections?.nativePropagation != false
        val propagationIndexes = if (nativeProjection == null && builtInPropagation) {
            SharedPropagationIndexes(problem, Mutex(concurrent))
        } else null
        // The bound managers are present for every linear objective and on a CSP, where no arm publishes to them.
        return SharedPools(
            if (linear && clausePeers) {
                SharedClausePool(
                    Mutex(concurrent),
                    shareMaxLbd = scenario.clauseShareMaxLbd,
                    shareMaxLen = scenario.clauseShareMaxLen,
                    softLimitBytes = scenario.sharingMemoryBytes,
                    booleanOnly = problem.numIntVars == 0,
                )
            } else {
                null
            },
            cuts,
            if (linear) SharedObjectiveBound(Mutex(concurrent), identity) else null,
            if (linear) SharedVarBounds(problem.numIntVars, Mutex(concurrent), identity.forObjective(null)) else null,
            IncumbentExchange.minimizing(),
            ContributionTally(Mutex(concurrent)),
            nativeProjection = nativeProjection,
            localSearchProjection = LocalSearchPreparation(
                problem,
                LocalSearchModel.of(problem).domains,
                Mutex(concurrent),
            ).takeIf { it.shareable },
            localSearchInvariants = InvariantNetworkPreparation(
                definitionalSweep,
                problem.numIntVars,
                problem.numBoolVars,
                Mutex(concurrent),
            ),
            identity = identity,
            acceptedIncumbents = acceptedIncumbents,
            propagationIndexes = propagationIndexes,
            rootLpPoint = if (linear) SharedRootLpPoint() else null,
        )
    }
}

internal class FinitePortfolioFactory(
    val armId: Int,
    val family: ArmFamily,
    private val create: (Int, Long, NodeBudget?) -> PortfolioWorker,
) {
    fun materialize(index: Int, seed: Long, nodeBudget: NodeBudget?): PortfolioWorker = create(index, seed, nodeBudget)
}
