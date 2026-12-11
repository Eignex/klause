package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.InvariantNetworkPreparation
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.permitsDefaultSparseShape
import com.eignex.klause.lp.bounding.permitsDefaultSparseSourceRows
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExecutionStrategy
import com.eignex.klause.solver.pipeline.ObjectiveCoordinateView
import com.eignex.klause.solver.pipeline.PreparedSourceHints
import com.eignex.klause.solver.pipeline.pipelineConfigError
import com.eignex.klause.solver.pipeline.prepareExecutionPlan
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.util.concurrent.Mutex

/**
 * Builds portfolio worker lists for caller-controlled execution. Each worker is bound to one finite source
 * invocation and its own execution assumptions.
 */
object PortfolioBuilder {
    private val integerRowOptimizationWorkers = setOf(
        BacktrackArm.SatOptimized.label, BacktrackArm.SelectorSwitch.label, BacktrackArm.LpDefault.label,
    )
    private val sparseRootWorkers = setOf(
        BacktrackArm.LpDefault.label, BacktrackArm.LpAggressive.label, BacktrackArm.LpConservative.label,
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
        objectiveCoordinates: ObjectiveCoordinateView? = null,
        bufferedPublications: Boolean = false,
        onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
        acceptedIncumbents: IncumbentSource<Sample, Double>? = null,
        onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
        onSession: ((String, PropagationSession) -> Unit)? = null,
        onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
        automaticIntegerRows: Boolean = false,
    ): List<FinitePortfolioFactory> {
        val facts = ProblemFacts.of(problem, profile, scenario.lpCeiling, objective) { recipe, eligibility ->
            onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(recipe, eligibility.admitted,
                eligibility.requirements.toString(), eligibility.declines))
        }
        val plan = PortfolioComposition.plan(scenario, facts)
        if (scenario.btPool != null &&
            plan.arms.any { it is BacktrackWorkerConfig && it.label == BacktrackArm.CoreGuided.label } &&
            (objective == null || !CoreGuidedSearch.admits(problem, objective))
        ) {
            pipelineConfigError(
                "bt-arm: core-guided requires a Boolean or integer objective on a model without real variables. " +
                    "Integer costs require exact feasibility and closed source bounds.",
            )
        }
        val defaultSparse = !scenario.bypassSparseDefaultGuard && facts.integerLinear &&
            scenario.permitsSparseRootDefault(problem, objective, facts.integerLinearRows) &&
            plan.arms.any { it is BacktrackWorkerConfig && it.label in sparseRootWorkers } &&
            permitsDefaultSparseSourceRows(problem, facts.integerLinearRows)
        val selected = if (automaticIntegerRows || defaultSparse) plan.arms.map { config ->
            if (config !is BacktrackWorkerConfig) return@map config
            val root = if (defaultSparse && config.label in sparseRootWorkers) {
                config.withDefaultSparseAdmission()
            } else config
            if (automaticIntegerRows && config.label in integerRowOptimizationWorkers) {
                root.withIntegerRowLearning(scopeFirstRow = config.label == BacktrackArm.SelectorSwitch.label)
            } else root
        } else plan.arms
        val residuals = if (scenario.reportLsResiduals) selected.map { it.withLsResiduals() } else selected
        val timed = if (scenario.reportLsPhaseTimes) residuals.map { it.withLsPhaseTimes() } else residuals
        val configs = if (bufferedPublications) timed.map {
            if (it is LocalSearchWorkerConfig) it.withBufferedPublications() else it
        } else timed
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
        val views = if (strategies.isEmpty()) null else sourceHints?.invoke(strategies)
        val selectedSweep = views?.sweep ?: definitionalSweep
        val selectedObjective = views?.objective ?: lsObjective
        val count = maxOf(configs.size, scenario.cores)
        val deferCore = scenario.cores == 1 && scenario.engine == EngineMix.MIXED && scenario.btPool == null
        val pools = poolsFor(
            scenario,
            problem,
            selectedSweep,
            objective,
            clausePeers = (0 until count).count { configs[it % configs.size] is BacktrackWorkerConfig } > 1,
            acceptedIncumbents = acceptedIncumbents,
        )
        return configs.mapIndexed { armId, config ->
            val family = when (config) {
                is BacktrackWorkerConfig, is CoreGuidedWorkerConfig -> ArmFamily.Backtrack
                is LocalSearchWorkerConfig -> ArmFamily.LocalSearch
                is AlnsWorkerConfig -> ArmFamily.Lns
            }
            FinitePortfolioFactory(armId, family) { index, seed, budget ->
                val observed = if (config is AlnsWorkerConfig) config.withSharingMemory(
                    scenario.sharingMemory, scenario.sharingMemoryWork,
                    scenario.sharingMemoryScratch, scenario.sharingMemoryBytes,
                ) else config
                val admitted = when {
                    config is CoreGuidedWorkerConfig && deferCore ->
                        scenario.diagnosticWorkLimit?.let { config.withWorkLimit(it) } ?: config.withActiveTimeLimit()
                    observed is AlnsWorkerConfig && scenario.diagnosticWorkLimit != null ->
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
                val privateCoordinates = objectiveCoordinates != null && bounded is LocalSearchWorkerConfig &&
                    config.label == LocalSearchArm.CblsPlateauIlsBasin.label &&
                    scenario.cores == 1 && scenario.engine == EngineMix.MIXED &&
                    scenario.lsPool == null && scenario.btPool == null
                val worker = if (privateCoordinates) {
                    bounded.materializeObjectiveCoordinates(
                        objectiveCoordinates, index, armId, seed, scenario.lsLambda, onEvent,
                    )
                } else bounded.materialize(
                    problem, index, armId, seed, scenario.lsLambda, objective, selectedObjective,
                    selectedSweep, onEvent, pools,
                )
                worker.bindEvidence(ModelIdentity.of(problem, objective)).also {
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
                        sourceMapping = if (privateCoordinates) WorkerSourceMapping.CHECKED_RECONSTRUCTION
                        else WorkerSourceMapping.WORKING_COORDINATES)
                    observe("portfolio", SearchEvent.WorkerAdmission(config.label, true,
                        requirements.toString(), emptyList(), selected = true, role = plan.seats[armId]))
                }
                worker
            }
        }
    }

    internal fun PortfolioScenario.permitsSparseRootDefault(
        problem: Problem,
        objective: LinearObjective?,
        rows: Long,
    ): Boolean {
        if (cores != 1 || engine != EngineMix.MIXED || kind != Kind.COP) return false
        if (btPool != null || lsPool != null || objective == null) return false
        if (lpCeiling.emphasis != LpEmphasis.DEFAULT ||
            LpTechnique.AUTOMATIC_SPARSE in lpCeiling.overrides ||
            lpCeiling.overrides[LpTechnique.SPARSE_TRIAL] == false ||
            !lpCeiling.resolved(LpTechnique.BOUNDING)
        ) return false
        return permitsDefaultSparseShape(problem, rows) && !problem.intBounds.hasOpenSides &&
            LpAutoConfig.compactSourceExceedsBaseCap(problem, rows)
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
        require(backtrackWorkers >= 0) { "backtrackWorkers must be ≥ 0" }
        val binding = runtimeBinding(problem, objective)
        val lsConfigs = if (lsLabels == listOf("all")) {
            LocalSearchWorkerConfig.ranked(kind)
        } else {
            lsLabels.map { LocalSearchWorkerConfig.byLabel(it) }
        }
        val arms = buildList<WorkerConfig> {
            addAll(lsConfigs)
            if (backtrackWorkers > 0) addAll(BacktrackWorkerConfig.diverse(kind, backtrackWorkers))
        }
        // Sharing would confound per-worker attribution. Distinct arms use their position as armId.
        return materialize(
            problem, arms, List(arms.size) { it }, seed, lsLambda, objective, lsObjective, definitionalSweep,
            onEvent, pools = null,
            binding = binding,
        )
    }

    private fun runtimeBinding(problem: BakedProblem, objective: LinearObjective?): EngineInvocation = EngineInvocation(
        problem.prepareExecutionPlan(objective, preferFinite = true),
        ModelIdentity.of(problem, objective),
        objective,
    )

    private fun bindRuntime(worker: PortfolioWorker, binding: EngineInvocation): PortfolioWorker = worker.bindSource(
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

    // armIds are attribution metadata only; the arm index offsets the seed.
    private fun materialize(
        problem: BakedProblem,
        arms: List<WorkerConfig>,
        armIds: List<Int>,
        seed: Long,
        lsLambda: Double,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        pools: SharedPools?,
        binding: EngineInvocation,
    ): List<PortfolioWorker> {
        val workers = materializeBound(arms.size, binding) { i ->
            arms[i].materialize(
                problem, i, armIds[i], seed, lsLambda, objective, lsObjective, definitionalSweep, onEvent, pools,
            ).bindEvidence(ModelIdentity.of(problem, objective))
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
    ): SharedPools? {
        if (scenario.engine == EngineMix.LOCAL_SEARCH) return null
        val identity = ModelIdentity.of(problem, objective)
        val concurrent = scenario.cores != 1
        val cuts = if (scenario.shareCuts) SharedCutPool(Mutex(concurrent)) else null
        // The bound managers are always present; on a CSP no arm publishes to them.
        return SharedPools(
            if (clausePeers) {
                SharedClausePool(
                    Mutex(concurrent),
                    measureMemory = scenario.sharingMemory,
                    memorySampleWork = scenario.sharingMemoryWork,
                    memorySampleScratchEntries = scenario.sharingMemoryScratch,
                    shareMaxLbd = scenario.clauseShareMaxLbd,
                    shareMaxLen = scenario.clauseShareMaxLen,
                    softLimitBytes = scenario.sharingMemoryBytes,
                    booleanOnly = problem.numIntVars == 0,
                )
            } else {
                null
            },
            cuts,
            SharedObjectiveBound(Mutex(concurrent), identity),
            SharedVarBounds(problem.numIntVars, Mutex(concurrent), identity.forObjective(null)),
            IncumbentExchange.minimizing(),
            ContributionTally(Mutex(concurrent)),
            nativeProjection = PropagationProblem(problem).takeIf { it.isNativeSatEligible },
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
