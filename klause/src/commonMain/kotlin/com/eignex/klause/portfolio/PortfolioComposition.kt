package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.stats.ProblemClass

/** Whether the problem is a constraint optimization or a pure satisfaction problem. */
enum class Kind {
    /** Constraint optimization: the model carries an objective to minimise. */
    COP,

    /** Pure satisfaction: any feasible assignment, or a proof that none exists. */
    CSP,
}

/** Which engine family the portfolio draws arms from. */
enum class EngineMix {
    /** Local-search arms only. */
    LOCAL_SEARCH,

    /** Complete backtrack arms only. */
    BACKTRACK,

    /** Both: local search streams incumbents while backtrack tightens and proves the bound. */
    MIXED,

    /** Hybrid ALNS arms only: a destroy/repair loop with CP repair. */
    ALNS,
}

/**
 * A point in the portfolio configuration space: compute width ([cores]), pool size ([arms]), [kind] and
 * [engine].
 *
 * [cores] and [arms] are independent: a single core still draws on a multi-arm pool, and when
 * `arms < cores` [PortfolioBuilder.build] replicates the composed arms across the extra lanes with distinct
 * seeds. Default local search keeps one walk across all core counts when every start poses the same LP.
 *
 * A curated mixed optimization pool first searches with its initial active roster. Additional
 * variants join after the first incumbent; an explicit pool uses every selected arm from the start.
 */
data class PortfolioScenario(
    /** Compute width. `1` selects the sequential executor; `> 1` the parallel one. */
    val cores: Int,
    /** Pool size. */
    val arms: Int,
    /** Whether the problem optimizes or only satisfies. */
    val kind: Kind,
    /** Which engine family supplies the arms. */
    val engine: EngineMix,
    /** Base RNG seed; each worker offsets it. */
    val seed: Long = 0L,
    /** Objective-shaping λ for the LS workers' optimize phase. */
    val lsLambda: Double = 1.0,
    /** The LP ceiling (`--lp`) each backtrack LP arm is capped under. `LpConfig.AGGRESSIVE` with no overrides
     *  leaves the arms uncapped. */
    val lpCeiling: LpConfig = LpConfig.AGGRESSIVE,
    /** Source tolerance semantics for the arms' continuous completion; see [BacktrackParams.toleranceCheck]. */
    val toleranceCheck: ((Sample) -> Boolean)? = null,
    /** Optional override of the local-search arm pool as per-arm factories; `null` uses the curated pool. */
    val lsPool: List<() -> LocalSearchRecipe>? = null,
    /** Optional override of the backtrack arm pool as per-arm factories; `null` uses the curated pool. */
    val btPool: List<() -> BacktrackRecipe>? = null,
    /** Optional edit applied to the [BacktrackParams] every backtrack arm builds, curated or from [btPool]. It
     *  changes how each arm is built, never which arms the model offers. */
    val btEdit: ((BacktrackParams) -> BacktrackParams)? = null,
    /** Optional arm compiled from the model's `int_search(...)` annotations. A mixed roster seats it for
     *  selector diversity; a backtrack pool of ≥ 2 arms gives it the last slot, so the leading complete recipe
     *  keeps slot 0. Ignored when [btPool] overrides the pool. */
    val annotationArm: BacktrackParams? = null,
    /** Whether the backtrack arms share globally valid LP cuts through a [SharedCutPool]. Sound either way,
     *  since only global cuts cross arms. */
    val shareCuts: Boolean = true,
    /** LBD bound of the cross-arm glue-clause exchange filter. */
    val clauseShareMaxLbd: Int = CLAUSE_SHARE_MAX_LBD,
    /** Length bound of the cross-arm glue-clause exchange filter. */
    val clauseShareMaxLen: Int = CLAUSE_SHARE_MAX_LEN,
    /**
     * Work a sequential-portfolio arm's first segment may spend, in charged node-equivalents.
     *
     * A segment bounded by time pauses somewhere different on every run, so the search diverges between
     * invocations; bounding it by work makes a segment a function of the model and the seed alone. The
     * whole-solve deadline still applies.
     */
    val sliceWork: Long = DEFAULT_SLICE_WORK,
    /** Share of the arm bandit's evidence kept across the first incumbent. */
    val phaseRetention: Double = Portfolio.DEFAULT_PHASE_RETENTION,
    /**
     * Non-improving segments before an observable arm reseeds; turn-capped scheduled segments count
     * equivalent base work segments. Whole lanes count each positive-work return. Zero disables reseeding.
     * Complete search retains its handle across tighter incumbent cutoffs.
     */
    val reseedStaleThreshold: Int = DEFAULT_RESEED_STALE_THRESHOLD,
    /** Optional solve-spanning decision-node allowance. Applied here so every arm that runs a backtrack engine
     *  spends the one counter, including arms that build their own [BacktrackParams] instead of drawing a
     *  [BacktrackRecipe] from a pool. */
    val nodeBudget: NodeBudget? = null,
    /** Collect the ordinary local-search arms' best committed residuals by factor kind. */
    val reportLsResiduals: Boolean = false,
    /** Record the ordinary local-search arms' active phase times. */
    val reportLsPhaseTimes: Boolean = false,
    /** Maximum node-equivalent allowance of a counted segment. */
    val maxSliceWork: Long = DEFAULT_MAX_SLICE_WORK,
    /** Geometric growth after an ordinary scheduled segment; preparation revisits keep the base allowance. */
    val sliceGrowth: Double = DEFAULT_SLICE_GROWTH,
    /** Opt-in single-lane diagnostic allowance in charged node-equivalents; null uses elapsed policy. */
    val diagnosticWorkLimit: Long? = null,
    /** Trial the bounded curated core before heuristic probes after ordinary complete-worker coverage. */
    val earlyCoreAdmission: Boolean = false,
    /** Bounded private objective-core refinement. */
    val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    /** Per-companion active lifetime inside the containing solve deadline. */
    val companionActiveMillis: Long = DEFAULT_COMPANION_ACTIVE_MILLIS,
    /** Stream physical phase/lifecycle events independently of work scheduling. */
    val reportPortfolioProgress: Boolean = false,
    /** Whether the caller selected arm counts, including the ordinary default count. */
    val explicitArms: Boolean = engine == EngineMix.LOCAL_SEARCH,
    /** Whether the LP deductions of the backtrack, core-guided, local-search and neighbourhood-repair arms accept
     *  float results within tolerances. A model with a positive feasibility tolerance sets it for a pool built
     *  without a solve request. */
    val numericalLp: Boolean = false,
    /** Gap within which the backtrack arms and the run end minimization; see [BacktrackParams.optimalityGap]. */
    val optimalityGap: OptimalityGap? = null,
    /** Drive every scheduling and admission decision from charged work instead of elapsed time. */
    val reproducible: Boolean = false,
    /** Whether the caller explicitly capped segment work via [maxSliceWork]. */
    val explicitMaxSliceWork: Boolean = maxSliceWork != DEFAULT_MAX_SLICE_WORK,
) {
    init {
        require(cores >= 1) { "cores must be ≥ 1" }
        require(!earlyCoreAdmission ||
            (cores == 1 && kind == Kind.COP && engine == EngineMix.MIXED && btPool == null)) {
            "core-early requires a mixed optimization pool with automatic backtrack workers on one core"
        }
        require(diagnosticWorkLimit == null || (cores == 1 && diagnosticWorkLimit > 0L)) {
            "portfolio-work requires one core and a positive work limit"
        }
        require(!reproducible || cores == 1) { "reproducible mode requires one core" }
        require(arms >= 1) { "arms must be ≥ 1" }
        require(clauseShareMaxLbd >= 0 && clauseShareMaxLen >= 0) { "clause-share filter bounds must be ≥ 0" }
        require(reseedStaleThreshold >= 0) { "reseedStaleThreshold must be >= 0" }
        require(sliceWork > 0L && maxSliceWork >= sliceWork) { "invalid work slice bounds" }
        require(sliceGrowth.isFinite() && sliceGrowth >= 1.0) { "sliceGrowth must be finite and >= 1" }
        require(phaseRetention in 0.0..1.0) { "phaseRetention must be in [0, 1]" }
        require(companionActiveMillis in 1..60_000) { "companionActiveMillis must be in [1, 60000]" }
    }

    /** Factories for the two execution shapes a scenario can take. */
    companion object {
        /** Default arm-pool size, larger than one so a single core still schedules a real pool. */
        const val DEFAULT_ARMS = 6

        /** Default work in an arm's first segment; later segments grow. */
        const val DEFAULT_SLICE_WORK = 5_000L

        // Keep the Int signature while distinguishing an omitted count from a request for the default count.
        private const val AUTOMATIC_ARMS = Int.MIN_VALUE

        /** A parallel portfolio over [cores] cores; [arms] defaults to one arm per core. */
        fun parallel(
            cores: Int,
            kind: Kind,
            engine: EngineMix = EngineMix.MIXED,
            seed: Long = 0L,
            arms: Int = AUTOMATIC_ARMS,
        ) = PortfolioScenario(cores = cores, arms = if (arms == AUTOMATIC_ARMS) cores else arms,
            kind = kind, engine = engine, seed = seed, explicitArms = arms != AUTOMATIC_ARMS)

        /** A single-core, bandit-scheduled portfolio over an [arms]-arm pool. */
        fun sequential(
            kind: Kind,
            engine: EngineMix = EngineMix.MIXED,
            seed: Long = 0L,
            arms: Int = AUTOMATIC_ARMS,
        ) = PortfolioScenario(cores = 1, arms = if (arms == AUTOMATIC_ARMS) DEFAULT_ARMS else arms,
            kind = kind, engine = engine, seed = seed, explicitArms = arms != AUTOMATIC_ARMS)
    }
}

// An arm's place in a pool, with the model and the exchanges its worker runs on. index is the arm's pool position and
// offsets the seed. armId is shared by replicas of one arm and is attribution metadata only, never scheduling or seed
// input.
internal class WorkerSite(
    val problem: BakedProblem,
    val index: Int,
    val armId: Int,
    val seed: Long,
    val lsLambda: Double,
    val definitionalSweep: DefinitionalSweep? = null,
    val onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
    val pools: SharedPools? = null,
) {
    fun poolsFor(model: ModelIdentity): SharedPools? = pools?.takeIf { it.identity?.matches(model) != false }

    fun eventsFrom(worker: String): ((SearchEvent) -> Unit)? = onEvent?.let { sink -> { event -> sink(worker, event) } }
}

// A composed arm not yet materialised; each arm builds its own worker, so the builder needs no engine switch.
internal sealed interface WorkerConfig {
    fun withNodeBudget(budget: NodeBudget): WorkerConfig
    fun withCoreRefinement(mode: CoreRefinementMode): WorkerConfig = this

    // LP deductions accept float results within tolerances; arms that solve no LP ignore it.
    fun withNumericalLp(): WorkerConfig = this
    fun withLsResiduals(): WorkerConfig = this
    fun withLsPhaseTimes(): WorkerConfig = this

    // The catalog label, before the engine prefix is added.
    val label: String

    fun materialize(site: WorkerSite, objective: LinearObjective?, lsObjective: IncrementalObjective?): PortfolioWorker

    // As materialize, minimizing a caller's score. An arm that needs a linear objective is rejected, since the
    // curated ranks never seat one and running it without its objective would silently change what the caller chose.
    fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker
}

internal fun WorkerConfig.rejectScore(): Nothing = pipelineConfigError(
    "$label minimizes only a LinearObjective and cannot join a portfolio over another Objective",
)

// This arm deciding its LPs in one arithmetic and accepting real points by [check], when there is one.
internal fun WorkerConfig.deciding(numericalLp: Boolean, check: ((Sample) -> Boolean)?): WorkerConfig {
    val decided = if (numericalLp) withNumericalLp() else this
    return if (check == null) decided else when (decided) {
        is BacktrackWorkerConfig -> decided.withToleranceCheck(check)
        is LocalSearchWorkerConfig -> decided.withToleranceCheck(check)
        is AlnsWorkerConfig -> decided.withToleranceCheck(check)
        else -> decided
    }
}

internal val PortfolioScenario.automaticLocalSearch: Boolean
    get() = engine == EngineMix.LOCAL_SEARCH && !explicitArms && lsPool == null

internal class PortfolioArmPlan(
    val arms: List<WorkerConfig>,
    val firstSolutionCount: Int,
    val roles: List<ArmRole?>,
    val seats: List<String>,
    val standbyArms: List<WorkerConfig> = emptyList(),
)

// A mixed pool is a roster seated by role; a single-engine pool is the prefix of that engine's rank.
internal object PortfolioComposition {

    // The curated ranks keep only the arms the model offers the needs of. A pool the caller chose outright, an
    // injected one or a single-engine mix, is built as asked, so a model it cannot run is declined rather than
    // replaced.
    fun compose(
        scenario: PortfolioScenario,
        facts: ProblemFacts = ProblemFacts.assumed(scenario.kind),
    ): List<WorkerConfig> = seated(scenario, facts).map { it.config }

    // A curated mixed optimization pool larger than its initial active roster searches for its first solution with
    // that prefix, leaving at least `cores` non-core arms active in parallel runs.
    internal fun plan(scenario: PortfolioScenario, facts: ProblemFacts): PortfolioArmPlan {
        val seated = seated(scenario, facts)
        val deferred = scenario.engine == EngineMix.MIXED && scenario.kind == Kind.COP &&
            scenario.lsPool == null && scenario.btPool == null
        val activeLimit = maxOf(PortfolioScenario.DEFAULT_ARMS, scenario.cores + 1)
        val first = if (deferred) minOf(seated.size, activeLimit) else seated.size
        val standby = lpStandbyArms(scenario, facts, seated)
        return PortfolioArmPlan(
            seated.map { it.config },
            first,
            seated.map { it.role },
            seated.map { it.report },
            standby,
        )
    }

    private fun lpStandbyArms(
        scenario: PortfolioScenario,
        facts: ProblemFacts,
        seated: List<SeatedArm>,
    ): List<WorkerConfig> {
        val eligible = scenario.engine == EngineMix.MIXED && scenario.btPool == null &&
            scenario.arms >= scenario.cores && facts.profile.problemClass != ProblemClass.Continuous &&
            seated.any { it.role == ArmRole.LpBounding } &&
            seated.any { it.config is BacktrackWorkerConfig && it.role != ArmRole.LpBounding } &&
            seated.none { (it.config as? BacktrackWorkerConfig)?.arm == BacktrackArm.ConflictDriven } &&
            BacktrackArm.ConflictDriven in BacktrackCatalog.rankedArms(scenario.kind, facts)
        if (!eligible) return emptyList()
        val edit = curatedEdit(scenario, facts)
        val raw = BacktrackWorkerConfig(
            BacktrackCatalog.recipe(BacktrackArm.ConflictDriven)
                .editing(edit)
                .capLp(scenario.lpCeiling)
                .spending(scenario.nodeBudget),
        )
        val decided = raw.deciding(scenario.numericalLp, scenario.toleranceCheck)
        val gap = scenario.optimalityGap
        val finalConfig = if (gap != null && decided is BacktrackWorkerConfig) {
            decided.withOptimalityGap(gap)
        } else {
            decided
        }
        return listOf(finalConfig)
    }

    private fun seated(scenario: PortfolioScenario, facts: ProblemFacts): List<SeatedArm> {
        val count = scenario.arms
        val arms = when (scenario.engine) {
            EngineMix.LOCAL_SEARCH -> lsArms(scenario, facts)
            EngineMix.BACKTRACK -> btArms(scenario, count, facts)
            EngineMix.MIXED -> mixedArms(scenario, facts)
            EngineMix.ALNS -> AlnsWorkerConfig.diverse(count, scenario.nodeBudget).map {
                SeatedArm(it.withConnectedRepairLp(scenario.lpCeiling), ArmRole.NeighbourhoodImprovement)
            }
        }
        val gap = scenario.optimalityGap
        return arms.map { arm ->
            val decided = arm.config.deciding(scenario.numericalLp, scenario.toleranceCheck)
            SeatedArm(
                if (gap != null && decided is BacktrackWorkerConfig) decided.withOptimalityGap(gap) else decided,
                arm.role, arm.needed,
            )
        }
    }

    private fun lsArms(scenario: PortfolioScenario, facts: ProblemFacts): List<SeatedArm> {
        val pool = scenario.lsPool
        val nodeBudget = scenario.nodeBudget
        if (pool != null) return List(scenario.arms) {
            val factory = pool[it % pool.size]
            SeatedArm(LocalSearchWorkerConfig(factory(), nodeBudget), (factory as? RankedRecipe<*>)?.role)
        }
        val order = LocalSearchCatalog.rankedArms(scenario.kind, facts.profile).filter { facts.offersAll(it.needs) }
        val single = scenario.automaticLocalSearch && facts.singleContinuousLeaf
        return List(if (single) 1 else scenario.arms) {
            val arm = order[it % order.size]
            SeatedArm(LocalSearchWorkerConfig(LocalSearchCatalog.recipe(arm), nodeBudget), arm.role)
        }
    }

    // The node budget is applied to the composed pool so that capping a run does not change which pool it composes.
    private fun btArms(scenario: PortfolioScenario, count: Int, facts: ProblemFacts): List<SeatedArm> {
        val btPool = scenario.btPool
        if (btPool != null) return List(count) {
            val config = injected(scenario, btPool[it % btPool.size])
            SeatedArm(config, config.arm?.role)
        }
        val base = BacktrackWorkerConfig.diverse(
            scenario.kind,
            if (facts.profile.problemClass == ProblemClass.Continuous && !scenario.explicitArms) 1 else count,
            scenario.lpCeiling,
            scenario.nodeBudget,
            facts,
            curatedEdit(scenario, facts),
        ).map { SeatedArm(it, it.arm?.role) }
        val annotation = annotation(scenario)
        return if (annotation == null || count < 2) base else base.dropLast(1) +
            SeatedArm(annotation, ArmRole.SelectorDiversity)
    }

    // The `--lp` ceiling caps an injected pool too, or `--lp` would be silently ignored whenever the caller
    // names its arms.
    private fun injected(scenario: PortfolioScenario, recipe: () -> BacktrackRecipe) = BacktrackWorkerConfig(
        recipe().editing(scenario.btEdit).capLp(scenario.lpCeiling).spending(scenario.nodeBudget),
    )

    private fun annotation(scenario: PortfolioScenario): BacktrackWorkerConfig? {
        val params = scenario.annotationArm ?: return null
        val bounded = if (params.maxLearnedClauses == null) {
            params.copy(
                nodeBudget = scenario.nodeBudget,
                maxLearnedClauses = ANNOTATION_MAX_LEARNED_CLAUSES,
                tieredLearnedDb = true,
            )
        } else {
            params.copy(nodeBudget = scenario.nodeBudget)
        }
        return BacktrackWorkerConfig(BacktrackWorkerConfig.ofParams(ANNOTATION, bounded))
    }

    // The caller's btEdit applies after the automatic satisfaction defaults.
    private fun curatedEdit(scenario: PortfolioScenario, facts: ProblemFacts): ((BacktrackParams) -> BacktrackParams)? {
        val edit = scenario.btEdit
        if (scenario.kind != Kind.CSP) return edit
        val clausal = facts.profile.problemClass == ProblemClass.Sat
        val boundedRoot = scenario.engine == EngineMix.BACKTRACK &&
            scenario.annotationArm == null &&
            (clausal || facts.profile.problemClass == ProblemClass.PseudoBoolean) && !facts.profile.optimizing
        // Root cut harvesting spends a satisfaction arm's first slice before node refutation.
        return { params ->
            val rootParams = if (params.lpConfig == null) {
                params
            } else {
                params.copy(lpPlan = params.lpPlan.copy(rootCutHarvest = false))
            }
            val defaults = if (boundedRoot) {
                rootParams.boundedRootMaintenance(
                    warmupWork = if (clausal) 4096L else 0L,
                    clausal = clausal,
                )
            } else {
                rootParams
            }
            edit?.invoke(defaults) ?: defaults
        }
    }

    private fun BacktrackParams.boundedRootMaintenance(
        warmupWork: Long,
        clausal: Boolean,
    ): BacktrackParams = copy(
        rootSimplification = true,
        rootSimplifyBatch = 256,
        rootProbeBatch = 2,
        rootProbeWork = 8192L,
        rootProbeImplications = false,
        rootProbeBinaryGate = clausal,
        rootProbeGeneralGate = !clausal,
        inprocessingWork = if (clausal) 4096L else 16384L,
        inprocessingRootWork = 256L,
        inprocessingProbeWork = if (clausal) 3072L else 12288L,
        inprocessingSubsumeWork = if (clausal) 0L else inprocessingSubsumeWork,
        inprocessingVivifyWork = if (clausal) 0L else inprocessingVivifyWork,
        inprocessingProbeInterval = 32768L,
        inprocessingInterval = 32L,
        inprocessingGrowth = 8,
        inprocessingCooldown = 32L,
        inprocessingWarmupWork = warmupWork,
    )

    // An optimization reads local search first, where incumbents drive the bound, and a satisfaction model
    // complete search first, which only it can refute.
    private fun mixedArms(scenario: PortfolioScenario, facts: ProblemFacts): List<SeatedArm> {
        val complete = completeRank(scenario, facts)
        if (facts.profile.problemClass == ProblemClass.Continuous &&
            !scenario.explicitArms && scenario.btPool == null && scenario.lsPool == null
        ) {
            complete.arms.firstOrNull()?.let { arm ->
                return listOf(SeatedArm(arm.make(), arm.role, needed = true))
            }
        }
        val local = localRank(scenario, facts)
        val ranks = when (scenario.kind) {
            Kind.COP -> listOfNotNull(local, complete, neighbourhoodRank(scenario, facts))
            Kind.CSP -> listOf(complete, local)
        }
        // A pinned arm warms in the order its role would: complete search first on an optimization.
        val lead = if (scenario.kind == Kind.COP) listOf(complete, local) else listOf(local, complete)
        val annotated = scenario.annotationArm != null && scenario.btPool == null
        val relaxation = complete.arms.any { it.role == ArmRole.LpBounding }
        val needed = ArmRole.needed(scenario.kind, facts, annotated, relaxation, scenario.cores)
        return PortfolioRoster.seat(needed, ranks, scenario.arms, lead)
    }

    private fun localRank(scenario: PortfolioScenario, facts: ProblemFacts): RosterRank {
        val pool = scenario.lsPool
        val budget = scenario.nodeBudget
        if (pool != null) {
            return RosterRank(pool.map { recipe ->
                RosterCandidate((recipe as? RankedRecipe<*>)?.role) {
                    LocalSearchWorkerConfig(recipe(), budget)
                }
            }, pinned = true)
        }
        val arms = LocalSearchCatalog.rankedArms(scenario.kind, facts.profile).filter { facts.offersAll(it.needs) }
        return RosterRank(arms.map { arm ->
            RosterCandidate(arm.role) { LocalSearchWorkerConfig(LocalSearchCatalog.recipe(arm), budget) }
        })
    }

    // The model's own search order leads the complete rank. It and the core worker hold private state, so
    // neither repeats on a fresh seed.
    private fun completeRank(scenario: PortfolioScenario, facts: ProblemFacts): RosterRank {
        val pool = scenario.btPool
        if (pool != null) {
            return RosterRank(pool.map { recipe ->
                RosterCandidate((recipe as? RankedRecipe<*>)?.role) { injected(scenario, recipe) }
            }, pinned = true)
        }
        val edit = curatedEdit(scenario, facts)
        val catalog = BacktrackCatalog.rankedArms(scenario.kind, facts).map { arm ->
            arm to if (arm == BacktrackArm.CoreGuided) {
                RosterCandidate(arm.role) { CoreGuidedWorkerConfig(scenario.nodeBudget, edit = scenario.btEdit) }
            } else {
                RosterCandidate(arm.role) {
                    BacktrackWorkerConfig(
                        BacktrackCatalog.recipe(arm).editing(edit).capLp(scenario.lpCeiling)
                            .spending(scenario.nodeBudget),
                    )
                }
            }
        }
        val source = annotation(scenario)?.let { RosterCandidate(ArmRole.SelectorDiversity) { it } }
        return RosterRank(
            listOfNotNull(source) + catalog.map { it.second },
            repeating = catalog.filter { it.first != BacktrackArm.CoreGuided }.map { it.second },
        )
    }

    // Hybrid ALNS with CP repair works around an incumbent, so a satisfaction model has nothing for it, and a
    // pool with a core per arm keeps its cores.
    private fun neighbourhoodRank(scenario: PortfolioScenario, facts: ProblemFacts): RosterRank? {
        if (scenario.cores >= scenario.arms || !facts.offersAll(AlnsWorkerConfig.NEEDS)) return null
        val arm = RosterCandidate(ArmRole.NeighbourhoodImprovement) {
            AlnsWorkerConfig(nodeBudget = scenario.nodeBudget)
                .withConnectedRepairLp(scenario.lpCeiling)
        }
        return RosterRank(listOf(arm), repeating = emptyList())
    }

    private const val ANNOTATION = "annotation"
}
