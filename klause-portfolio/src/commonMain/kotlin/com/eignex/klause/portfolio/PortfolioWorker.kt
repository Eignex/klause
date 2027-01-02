package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.engine.Session
import com.eignex.klause.engine.SolverParams
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.meta.weighted.WeightedClauseSearch
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

/**
 * One configured engine instance in a [Portfolio]: a [Session] with the base params it runs under, erased behind
 * closures so one portfolio can hold workers of different engines. Construct via [of].
 */
class PortfolioWorker private constructor(
    /** Id for progress and telemetry, such as `ls/cbls/fixed`. */
    val label: String,
    /** Index of this worker's arm in the composed pool; replicas of one arm share it. */
    val armId: Int,
    private val solveFn: (ExecutionControl, Long?) -> SolveResult,
    private val improvementsFn: (() -> Double, Sample?, ExecutionControl, Long?) -> Sequence<MinimizeResult>,
    private val withInstructions: Boolean,
    private val samplesFn: (ExecutionControl) -> Sequence<Sample> = { emptySequence() },
    private val resumableFn: ((() -> Double, IncumbentSource<Sample, *>?, ExecutionControl?, Sample?) ->
        ResumableSearch?)? = null,
    private val resumableSolveFn: ((ExecutionControl?) -> ResumableSolve?)? = null,
    private val closeFn: () -> Unit = {},
) : AutoCloseable {

    /** Solve once, honouring [cancel] (set when a sibling wins the race). */
    fun solve(cancel: ExecutionControl, maxInstructions: Long? = null): SolveResult = solveFn(cancel, maxInstructions)

    @InternalKlauseApi
    var sharedPools: SharedPools? = null

    @InternalKlauseApi
    var nativeProjection: PropagationProblem? = null

    @InternalKlauseApi
    var sharedPropagationIndexes: SharedPropagationIndexes? = null

    @InternalKlauseApi
    var weightedClauseProof: WeightedClauseProof? = null

    // Each contribution earns this worker that contribution's signal.
    @InternalKlauseApi
    var sharing: Set<Contribution> = emptySet()

    @InternalKlauseApi
    var sharingMeter: SharingMeter? = null

    internal var onSharingImport: ((SharingChannel, Long, Int) -> Unit)? = null
        set(value) {
            field = value
            sharingMeter?.onImport = value
        }

    // In the pool's objective units; null closes bounds exactly.
    @InternalKlauseApi
    var optimalityGap: OptimalityGap? = null

    // Values the points of a caller's score, shared by every worker of a pool; null for a linear objective.
    @InternalKlauseApi
    var scorer: ObjectiveScorer? = null

    @InternalKlauseApi
    val signals: Set<Signal>
        get() = (if (withInstructions) COUNTED_SIGNALS else SEARCH_SIGNALS) + sharing.map { it.signal }

    /** Whether this worker accepts the counted instruction budget used to schedule LS segments. */
    val acceptsInstructionBudget: Boolean get() = withInstructions

    @InternalKlauseApi
    var backtrackArm: BacktrackArm? = null

    @InternalKlauseApi
    var family: ArmFamily = if (withInstructions) ArmFamily.LocalSearch else ArmFamily.Backtrack

    @InternalKlauseApi
    var restartingSearch: Boolean = false

    // Solves the LP at every node of a tree it never restarts, so its nodes and failures are LP progress.
    @InternalKlauseApi
    var lpTree: Boolean = false

    @InternalKlauseApi
    var atomicOptimizationOpening: Boolean = false

    // Null outside a composed roster.
    @InternalKlauseApi
    var role: String? = null

    @InternalKlauseApi
    var improvementOnly: Boolean = false

    @InternalKlauseApi
    var firstWitnessOnly: Boolean = false

    @InternalKlauseApi
    var auxiliaryProof: Boolean = false

    // Runs a search the source brings itself. When [continuedShare] is set, it opens the first round unless it ran
    // beforehand, is owed CONTINUED_SEARCH_SHARE of the run until there is a solution, and gets more only while the
    // best one is its own; otherwise it yields the lane to free peers once it has taken its opening turn.
    @InternalKlauseApi
    var leads: Boolean = false

    @InternalKlauseApi
    var continuedShare: Boolean = true

    // What that search spent before this portfolio, or null when it starts here.
    @InternalKlauseApi
    var advance: SearchAdvance? = null

    @InternalKlauseApi
    var earlyCoreTrial: Boolean = false

    @InternalKlauseApi
    var retainInitialProofCoverage: Boolean = false

    @InternalKlauseApi
    var startAfterIncumbent: Boolean = false

    @InternalKlauseApi
    var standbyForLp: Boolean = false
    private var ensureMaterializedFn: (() -> PortfolioWorker)? = null
    private var materializedWorker: PortfolioWorker? = null
    internal fun ensureMaterialized() {
        ensureMaterializedFn?.invoke().let {}
    }

    internal var constructionNanos: Long = 0
    internal var createdNanos: Long = 0
    internal var onLifecycle: ((PortfolioLifecycleKind, Long) -> Unit)? = null
        set(value) {
            field = value
            materializedWorker?.onLifecycle = value
        }

    @InternalKlauseApi
    fun observeLifecycle(kind: PortfolioLifecycleKind, version: Long = 0) {
        onLifecycle?.invoke(kind, version)
    }

    @InternalKlauseApi
    var controlsObjectiveCutoff: Boolean = false

    private var configuredModel: ModelIdentity? = null
    private var provesSourceResults = true

    @InternalKlauseApi
    var sourceBinding: SourceWorkerBinding? = null
        private set

    @InternalKlauseApi
    val evidenceModel: ModelIdentity? get() = sourceBinding?.model ?: configuredModel

    @InternalKlauseApi
    val permitsSourceProofs: Boolean get() = sourceBinding?.provesResults ?: provesSourceResults
    internal val evidenceScope: SourceScope? get() = sourceBinding?.scope

    @InternalKlauseApi
    val evidenceInvocation: EngineInvocation? get() = sourceBinding?.invocation

    @InternalKlauseApi
    val sharingInvocation: EngineInvocation? get() = sourceBinding?.sharingInvocation

    @InternalKlauseApi
    var executionAssumptions: Assumptions? = null
        private set

    @InternalKlauseApi
    fun bindSource(binding: SourceWorkerBinding): PortfolioWorker = also {
        require(evidenceModel?.matches(binding.model) != false) { "binding differs from the worker model" }
        require(permitsSourceProofs || !binding.provesResults) { "binding cannot promote witness authority" }
        val existing = sourceBinding
        require(existing == null || existing.matches(binding)) { "worker cannot change its source binding" }
        if (existing == null) {
            binding.sharingInvocation?.let { invocation ->
                sharedPools?.bounds?.bindInvocation(invocation)
                sharedPools?.varBounds?.bindInvocation(invocation)
            }
            sourceBinding = binding
        }
    }

    internal fun certificateFor(kind: EvidenceKind, completion: CompletedEngineResult): EvidenceCertificate? {
        val model = evidenceModel ?: return null
        if (!permitsSourceProofs || evidenceScope != completion.scope) return null
        val runtime = evidenceInvocation
        if (runtime != null && completion.invocation?.let { runtime.matches(it) } != true) return null
        if ((evidenceInvocation == null) != (completion.invocation == null)) return null
        return EvidenceCertificate.completed(model, kind, completion)
    }

    @InternalKlauseApi
    fun bindEvidence(model: ModelIdentity, provesResults: Boolean = true): PortfolioWorker = also {
        require(evidenceModel?.matches(model) != false) { "worker cannot change its model or objective" }
        require(sourceBinding == null || permitsSourceProofs == (permitsSourceProofs && provesResults)) {
            "worker cannot change its source authority"
        }
        configuredModel = model
        provesSourceResults = provesSourceResults && provesResults
    }

    /**
     * Opens a pause/resume handle over this worker's optimisation, or `null` when the engine cannot pause.
     * [readBound] exposes the portfolio's shared best objective for bound pruning.
     */
    fun newResumableSearch(readBound: () -> Double): ResumableSearch? =
        resumableFn?.invoke(readBound, null, null, null)

    @InternalKlauseApi
    fun newResumableSearch(
        readBound: () -> Double,
        cancellation: ExecutionControl,
        warmStart: Sample? = null,
        sharedIncumbents: IncumbentSource<Sample, *>? = null,
    ): ResumableSearch? = resumableFn?.invoke(readBound, sharedIncumbents, cancellation, warmStart)

    /** Opens a pause/resume handle over this worker's satisfaction search, or `null` when the engine cannot pause. */
    fun newResumableSolve(): ResumableSolve? = resumableSolveFn?.invoke(null)

    internal fun newResumableSolve(cancellation: ExecutionControl): ResumableSolve? =
        resumableSolveFn?.invoke(cancellation)

    /**
     * Streams improving incumbents. [readBound] exposes the portfolio's shared best objective to engines that
     * prune on it. [warmStart] is the portfolio's incumbent, used by engines with a warm-start seam. Every worker
     * minimises the same canonical objective, so [MinimizeResult.objectiveValue] is comparable across the pool.
     */
    fun improvements(
        readBound: () -> Double,
        cancel: ExecutionControl,
        warmStart: Sample? = null,
        maxInstructions: Long? = null,
    ): Sequence<MinimizeResult> = improvementsFn(readBound, warmStart, cancel, maxInstructions)

    /** Stream diverse samples, honouring [cancel] (set when the collector stops). */
    fun samples(cancel: ExecutionControl): Sequence<Sample> = samplesFn(cancel)

    private var extraClose: (() -> Unit)? = null

    @InternalKlauseApi
    fun alsoClose(resource: AutoCloseable?): PortfolioWorker {
        if (resource == null) return this
        val previous = extraClose
        extraClose = {
            try {
                resource.close()
            } finally {
                previous?.invoke()
            }
        }
        return this
    }

    override fun close() {
        try {
            closeFn()
        } finally {
            extraClose?.invoke()
        }
    }

    @InternalKlauseApi
    fun projectWeightedClauses(
        model: ModelIdentity,
        relaxation: WeightedClauseRelaxation,
        lifetime: ExecutionControl,
    ): PortfolioWorker {
        val projection = WeightedClauseProof(this, relaxation, lifetime)
        return PortfolioWorker(
            label = label,
            armId = armId,
            solveFn = { _, _ -> error("weighted-clause worker only minimizes") },
            improvementsFn = { bound, warm, cancel, limit ->
                projection.reset()
                val seed = warm?.let { relaxation.extend(it, cancel) }
                improvements(bound, cancel, seed, limit).map(projection::finish)
            },
            resumableFn = resumableFn?.let { open ->
                { bound, shared, cancel, warm ->
                    projection.reset()
                    val seed = warm?.let { relaxation.extend(it, cancel ?: lifetime) }
                    val sharedRelaxed = shared?.let { relaxation.sharedIncumbents(it, lifetime) }
                    open(bound, sharedRelaxed, cancel, seed)
                        ?.let { WeightedClauseSearch(it, projection::project, projection::finish) }
                }
            },
            withInstructions = withInstructions,
            closeFn = {
                projection.reset()
                close()
            },
        ).bindEvidence(model, provesResults = permitsSourceProofs).also { worker ->
            worker.backtrackArm = backtrackArm
            worker.family = family
            worker.restartingSearch = restartingSearch
            worker.lpTree = lpTree
            worker.atomicOptimizationOpening = atomicOptimizationOpening
            worker.controlsObjectiveCutoff = controlsObjectiveCutoff
            worker.auxiliaryProof = auxiliaryProof
            worker.leads = leads
            worker.continuedShare = continuedShare
            worker.advance = advance
            worker.nativeProjection = nativeProjection
            worker.sharingMeter = sharingMeter
            worker.sharing = sharing
            worker.optimalityGap = optimalityGap
            worker.standbyForLp = standbyForLp
            worker.weightedClauseProof = projection
        }
    }

    /** Factory for type-erased workers over a concrete typed session. */
    companion object {
        /**
         * Wraps a typed [session] and base [params] as a type-erased worker. [objective] may be null for a
         * satisfaction-only worker, on which [improvements] fails fast. [withBound] injects the shared objective
         * bound and [withWarmStart] a portfolio incumbent into the params; pass null for an engine without that
         * seam. [withSharedIncumbents] injects the verified incumbents that bound rounds. [withInstructionBudget]
         * installs a counted per-segment allowance; engines without a deterministic segment counter leave it null.
         *
         * The session's engine must search the kind of [objective] given. Workers that minimize one caller's score
         * together share a guard around it, which only `PortfolioBuilder` installs, so a pool of workers wrapped here
         * holds one worker for an [Objective] that is not a [LinearObjective].
         */
        fun <P : SolverParams> of(
            label: String,
            armId: Int,
            session: Session<P>,
            params: P,
            objective: Objective? = null,
            withWarmStart: ((P, Sample) -> P)? = null,
            withInstructionBudget: ((P, Long) -> P)? = null,
            withSharedIncumbents: ((P, IncumbentSource<Sample, *>) -> P)? = null,
            withBound: ((P, () -> Double) -> P)? = null,
        ): PortfolioWorker {
            val scorer = objective?.takeIf { it !is LinearObjective }?.let(ObjectiveScorer::of)
            val searched = scorer ?: objective

            // withCancellation declares a SolverParams return on the interface but every
            // backend overrides it covariantly to return its own P; the cast is sound.
            @Suppress("UNCHECKED_CAST")
            fun withCancel(c: ExecutionControl): P = params.withCancellation(c) as P

            fun withInstructions(p: P, maxInstructions: Long?): P {
                val budget = withInstructionBudget
                return if (maxInstructions != null && budget != null) budget(p, maxInstructions) else p
            }
            val resumableFn: ((() -> Double, IncumbentSource<Sample, *>?, ExecutionControl?, Sample?) ->
                ResumableSearch?)? =
                if (searched != null) {
                    { readBound, shared, cancellation, warmStart ->
                        val base = cancellation?.let(::withCancel) ?: params
                        var p = withBound?.invoke(base, readBound) ?: base
                        if (shared != null && withSharedIncumbents != null) p = withSharedIncumbents(p, shared)
                        if (warmStart != null && withWarmStart != null) p = withWarmStart(p, warmStart)
                        session.resumable(searched, p)
                    }
                } else {
                    null
                }
            return PortfolioWorker(
                label = label,
                armId = armId,
                solveFn = { c, maxInstructions ->
                    session.solve(withInstructions(withCancel(c), maxInstructions))
                },
                improvementsFn = { readBound, warmStart, c, maxInstructions ->
                    val minimized = requireNotNull(searched) {
                        "PortfolioWorker '$label' was built without an objective; cannot stream improvements"
                    }
                    var p = withInstructions(withCancel(c), maxInstructions)
                    p = withBound?.invoke(p, readBound) ?: p
                    if (warmStart != null && withWarmStart != null) p = withWarmStart(p, warmStart)
                    session.improvements(minimized, p)
                },
                samplesFn = { c -> session.samples(withCancel(c)) },
                resumableFn = resumableFn,
                resumableSolveFn = { cancellation ->
                    session.resumableSolve(cancellation?.let(::withCancel) ?: params)
                },
                withInstructions = withInstructionBudget != null,
                closeFn = { session.close() },
            ).also {
                it.executionAssumptions = params.assumptions
                it.scorer = scorer
            }
        }

        // A worker over an engine with no Session. With resumable, a Portfolio resumes one handle each segment
        // instead of calling solve.
        @InternalKlauseApi
        fun ofSolve(
            label: String,
            armId: Int,
            countsInstructions: Boolean = false,
            resumable: (() -> ResumableSolve)? = null,
            assumptions: Assumptions? = null,
            solve: (ExecutionControl, Long?) -> SolveResult,
        ): PortfolioWorker = PortfolioWorker(
            label = label,
            armId = armId,
            solveFn = solve,
            improvementsFn = { _, _, _, _ -> error("PortfolioWorker '$label' cannot stream improvements") },
            resumableSolveFn = resumable?.let { open -> { _ -> open() } },
            withInstructions = countsInstructions,
        ).also { it.executionAssumptions = assumptions }

        // An optimizing worker over an engine with no Session. With resumable, a Portfolio resumes one handle each
        // segment instead of calling improvements.
        @InternalKlauseApi
        fun ofMinimize(
            label: String,
            armId: Int,
            countsInstructions: Boolean = false,
            resumable: ((readBound: () -> Double) -> ResumableSearch)? = null,
            assumptions: Assumptions? = null,
            improvements: (() -> Double, Sample?, ExecutionControl, Long?) -> Sequence<MinimizeResult>,
        ): PortfolioWorker = PortfolioWorker(
            label = label,
            armId = armId,
            solveFn = { _, _ -> error("PortfolioWorker '$label' only minimizes") },
            improvementsFn = improvements,
            resumableFn = resumable?.let { open -> { readBound, _, _, _ -> open(readBound) } },
            withInstructions = countsInstructions,
        ).also { it.executionAssumptions = assumptions }

        // An optimizing worker whose search reads the verified incumbents themselves, not only the cutoff they imply.
        // It runs by slice only.
        @InternalKlauseApi
        fun ofIncumbents(
            label: String,
            armId: Int,
            resumable: (IncumbentSource<Sample, *>) -> ResumableSearch,
        ): PortfolioWorker = PortfolioWorker(
            label = label,
            armId = armId,
            solveFn = { _, _ -> error("PortfolioWorker '$label' only minimizes") },
            improvementsFn = { _, _, _, _ -> error("PortfolioWorker '$label' runs only by slice") },
            resumableFn = { _, incumbents, _, _ -> resumable(incumbents ?: IncumbentSource<Sample, Nothing> { null }) },
            withInstructions = false,
        )

        internal fun lazy(
            descriptor: PortfolioWorkerDescriptor,
            concurrent: Boolean = false,
            materialize: () -> PortfolioWorker,
        ): PortfolioWorker {
            val guard = Mutex(concurrent)
            var built: PortfolioWorker? = null
            var factory: (() -> PortfolioWorker)? = materialize
            var closed = false
            lateinit var wrapper: PortfolioWorker

            fun ensure(): PortfolioWorker = guard.withLock {
                built?.let { return@withLock it }
                check(!closed) { "portfolio worker '${descriptor.label}' is closed" }
                val create = checkNotNull(factory)
                val real = create()
                built = real
                factory = null
                wrapper.materializedWorker = real
                wrapper.ensureMaterializedFn = null
                real.onLifecycle = wrapper.onLifecycle
                wrapper.onSharingImport?.let { real.sharingMeter?.onImport = it }
                wrapper.sharingMeter = real.sharingMeter
                wrapper.weightedClauseProof = real.weightedClauseProof
                wrapper.atomicOptimizationOpening = real.atomicOptimizationOpening
                wrapper.controlsObjectiveCutoff = real.controlsObjectiveCutoff
                wrapper.restartingSearch = real.restartingSearch
                wrapper.lpTree = real.lpTree
                wrapper.nativeProjection = real.nativeProjection
                wrapper.sharedPropagationIndexes = real.sharedPropagationIndexes
                wrapper.constructionNanos = real.constructionNanos
                wrapper.createdNanos = real.createdNanos
                real
            }

            wrapper = PortfolioWorker(
                label = descriptor.label,
                armId = descriptor.armId,
                solveFn = { c, maxInstructions -> ensure().solve(c, maxInstructions) },
                improvementsFn = { readBound, warmStart, c, maxInstructions ->
                    ensure().improvements(readBound, c, warmStart, maxInstructions)
                },
                samplesFn = { c -> ensure().samples(c) },
                resumableFn = { readBound, shared, cancellation, warmStart ->
                    val real = ensure()
                    real.resumableFn?.invoke(readBound, shared, cancellation, warmStart)
                },
                resumableSolveFn = { cancellation ->
                    val real = ensure()
                    real.resumableSolveFn?.invoke(cancellation)
                },
                withInstructions = descriptor.withInstructions,
                closeFn = {
                    val toClose = guard.withLock {
                        closed = true
                        factory = null
                        wrapper.ensureMaterializedFn = null
                        built
                    }
                    toClose?.close()
                },
            ).also {
                it.family = descriptor.family
                it.backtrackArm = descriptor.backtrackArm
                it.role = descriptor.role
                it.auxiliaryProof = descriptor.auxiliaryProof
                it.earlyCoreTrial = descriptor.earlyCoreTrial
                it.retainInitialProofCoverage = descriptor.retainInitialProofCoverage
                it.firstWitnessOnly = descriptor.firstWitnessOnly
                it.startAfterIncumbent = descriptor.startAfterIncumbent
                it.improvementOnly = descriptor.improvementOnly
                it.standbyForLp = descriptor.standbyForLp
                it.restartingSearch = descriptor.restartingSearch
                it.atomicOptimizationOpening = descriptor.atomicOptimizationOpening
                it.controlsObjectiveCutoff = descriptor.controlsObjectiveCutoff
                it.sharing = descriptor.sharing
                it.sharedPools = descriptor.sharedPools
                it.optimalityGap = descriptor.optimalityGap
                it.scorer = descriptor.scorer
                it.nativeProjection = descriptor.sharedPools?.nativeProjection
                it.sharedPropagationIndexes = descriptor.sharedPools?.propagationIndexes
                it.executionAssumptions = descriptor.executionAssumptions
                it.ensureMaterializedFn = ::ensure
                descriptor.evidenceModel?.let { model ->
                    it.bindEvidence(model, provesResults = descriptor.permitsSourceProofs)
                }
            }
            return wrapper
        }

        @InternalKlauseApi
        fun ofWeightedMinimize(
            label: String,
            armId: Int,
            resumable: (ExecutionControl?, Sample?) -> ResumableSearch,
            improvements: (Sample?, ExecutionControl, Long?) -> Sequence<MinimizeResult>,
        ): PortfolioWorker = PortfolioWorker(
            label = label,
            armId = armId,
            solveFn = { _, _ -> error("weighted-clause worker only minimizes") },
            improvementsFn = { _, warm, cancel, limit -> improvements(warm, cancel, limit) },
            resumableFn = { _, _, cancel, warm -> resumable(cancel, warm) },
            withInstructions = true,
        )
    }
}

// A worker over local-search parameters, which take a warm start and an instruction budget.
@InternalKlauseApi
fun localSearchWorker(
    label: String,
    armId: Int,
    session: Session<LocalSearchParams>,
    params: LocalSearchParams,
    objective: Objective?,
): PortfolioWorker = PortfolioWorker.of(
    label,
    armId,
    session,
    params,
    objective,
    withWarmStart = { p, sample -> p.copy(initialAssignment = sample) },
    withInstructionBudget = { p, limit ->
        p.copy(maxInstructions = minOf(p.maxInstructions ?: Long.MAX_VALUE, limit))
    },
)
