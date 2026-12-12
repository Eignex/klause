@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.IncumbentBootstrapSearch
import com.eignex.klause.solver.InstructionSlicedSearch
import com.eignex.klause.solver.InstructionSlicedSolve
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.result.BooleanProofStats
import com.eignex.klause.solver.result.HeuristicStartStats
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.UnsoundnessException
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withStopFlag
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.parallelRun
import com.eignex.util.numbers.saturatedAdd
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.math.ceil
import kotlin.random.Random
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal fun initialProbeFraction(arm: Int, eligible: List<Int>, weights: IntArray): Double {
    val weight = weights.getOrElse(arm) { 1 }.toLong()
    val total = eligible.sumOf { weights.getOrElse(it) { 1 }.toLong() }.coerceAtLeast(weight)
    return weight.toDouble() / total
}

/**
 * Bandit-scheduled portfolio of [PortfolioWorker] arms built by [PortfolioBuilder], mixing local
 * search, backtrack and ALNS. Each lane claims an arm selected by [UnivariateBandit], runs one
 * segment and settles its reward. An arm runs on at most one lane at a time. Until a witness is
 * accepted, scheduled lanes owe complete-search arms their share of elapsed time. With an incumbent, retained
 * non-restarting proof workers share half the time since its last improvement; other turns favor progress.
 * With a lane per arm, each arm runs for the whole solve.
 *
 * The shared incumbent cutoff prunes backtrack arms and its assignment warm-starts local-search
 * arms. [RewardLedger] scores contributions per unit of work against the pool's rate: first
 * feasibility, objective improvement, proven lower-bound increases, root deductions and residual
 * violation improvements ([ProgressCredit]). It begins a new reward phase at first feasibility.
 * [ContributionTally] credits peers' use of imported clauses, cuts and bounds.
 *
 * [ResumableSearch] and [ResumableSolve] handles retain traversal, learned clauses, heuristics
 * and warm-start state across segments. Local-search satisfaction handles retain assignment,
 * RNG and restart state. Optimizing arms without handles restart from the shared incumbent.
 * Counted segment allowances grow by [sliceGrowth] equally across arms so restarting searches
 * can explore deeper while scheduled work shares remain comparable.
 *
 * [reseedStaleThreshold] rebuilds plateaued observable or restart-configured workers from the
 * shared incumbent. Complete search without restarts retains its traversal and imports tighter
 * cutoffs, since a segment without improvement can advance an optimality proof.
 *
 * [witnessCheck] validates reported models and incumbents and rejects infeasibility claims when
 * a verified solution exists. A faulty arm is retired, its claim discarded and [onFault] notified.
 */
class Portfolio(
    /** The arms; each carries its own engine, params, and objective form. */
    val workers: List<PortfolioWorker>,
    /** Arm-selection policy over rewards in `[0, 1]`; see [thompson] for the default. */
    private val bandit: UnivariateBandit,
    /** Threads running segments at once; capped at the number of arms, since an arm runs on one lane at a time. */
    lanes: Int = 1,
    /** First time slice of a non-resumable arm: the only bound on one with no work counter, an outer one on a
     *  counted arm. */
    private val baseSliceMillis: Long = 2_000,
    /** Cap on a single segment's time slice. */
    private val maxSliceMillis: Long = 60_000,
    /** Geometric growth applied to a restarting arm's slice after each segment. */
    private val sliceGrowth: Double = 1.5,
    /**
     * Work the first segment of a counted arm spends; later segments grow by [sliceGrowth] up to [maxSliceWork].
     *
     * Work is measured in node-equivalents for every engine: a backtrack arm spends one per search node plus its LP
     * work, a local-search or ALNS arm one per [lsInstructionsPerWork] instructions. A common unit gives every arm a
     * comparable turn.
     *
     * A counted segment ends at its work or its time slice, whichever comes first. A work-bound segment pauses at
     * the same point for the same incoming state, where a time-bound one pauses somewhere different on every run.
     * The time slice covers models where [lsInstructionsPerWork] misprices an arm's steps.
     */
    private val baseSliceWork: Long = 5_000,
    /** Cap on a single counted segment's work. */
    private val maxSliceWork: Long = 150_000,
    /** Wall-clock cap on a counted arm's probe segment, which every arm runs before the policy has seen any. */
    private val probeSliceMillis: Long = 1_000,
    /** Local-search instructions that cost as much as one search node. */
    private val lsInstructionsPerWork: Double = LS_INSTRUCTIONS_PER_WORK,
    /**
     * Non-improving segments before an observable arm reseeds; scheduled restarting backtrack arms count
     * equivalent base work segments. Whole lanes count each positive-work return. `0` disables re-seeding.
     */
    private val reseedStaleThreshold: Int = 3,
    /**
     * Share of the bandit's evidence that survives the first incumbent. Finding a solution and improving one are
     * different jobs, so the improvement phase starts with a weak memory of the feasibility phase. Applies to
     * [thompson]'s policy and to priced family evidence; another policy keeps its evidence.
     */
    private val phaseRetention: Double = DEFAULT_PHASE_RETENTION,
    /** The model's classification, which sets the lean each engine family starts from; null leans none. */
    private val profile: ProblemProfile? = null,
    /** Checks every result an arm claims before it is accepted; null trusts the arms. */
    private val witnessCheck: WitnessCheck? = null,
    /** Told about each arm the run quarantines for a refuted claim. */
    private val onFault: ((ArmFault) -> Unit)? = null,
    /**
     * Least share of the run's segment time each arm is owed; empty owes none. An arm below its share is scheduled
     * before the policy chooses, so a complete search that earns no credit until it proves something is not starved.
     */
    private val minShares: DoubleArray = DoubleArray(0),
    /** Charged-work scheduling and streaming diagnostics; null uses elapsed-time scheduling. */
    private val diagnostics: PortfolioDiagnostics? = null,
    /** Optional reward policy, independent of coverage and admission; null uses ordinary rewards. */
    private val rewardPolicy: PortfolioRewardPolicy? = null,
    /** Physical progress stream; it grants no deterministic scheduling or proof authority. */
    private val onProgress: ((PortfolioEvent) -> Unit)? = null,
) : PortfolioExecutor {
    internal var runTimeSource: TimeSource.WithComparableMarks = TimeSource.Monotonic
    internal var workerExitReporting: Boolean = onProgress != null
    internal var invocationStarted: TimeMark? = null
    internal var nodeBudget: NodeBudget? = null
    internal var reserveBeforeIncumbentOnly: Boolean = false
    internal var disjointBooleanProof: Boolean = false
    internal var disjointBooleanProbe: Boolean = false
    internal var automaticBooleanProof: Boolean = false
    internal var lastBooleanProofProbeWork: Long = 0L
        private set
    internal var lastBooleanProofProbeSegments: Int = 0
        private set
    internal var lastBooleanProofRetainedProbes: Int = 0
        private set
    internal var lastBooleanProofPartitionLiteral: Int? = null
        private set
    internal var lastBooleanProofTasks: Int = 0
        private set
    internal var lastBooleanProofCompleted: Int = 0
        private set
    internal var lastBooleanProofWork: Long = 0L
        private set
    internal var lastBooleanProofDecline: String? = null
        private set
    internal var incumbentProbeArms: Set<Int> = emptySet()
    internal var initialProbeWeights: IntArray = intArrayOf()
        set(value) {
            require(value.isEmpty() || value.size == workers.size)
            require(value.all { it > 0 })
            field = value.copyOf()
        }
    internal var initialProbeRanks: IntArray = intArrayOf()
        set(value) {
            require(value.isEmpty() || value.size == workers.size)
            require(value.all { it in workers.indices } && value.distinct().size == value.size)
            field = value.copyOf()
        }
    internal var initialHeuristicArms: Set<Int> = emptySet()
        set(value) {
            require(value.all {
                it in workers.indices &&
                    workers[it].family in setOf(ArmFamily.LocalSearch, ArmFamily.Lns)
            })
            field = value.toSet()
        }
    internal var initialHeuristicTargets: Set<Int>? = null
        set(value) {
            require(value == null || value.all {
                it in workers.indices &&
                    workers[it].family in setOf(ArmFamily.LocalSearch, ArmFamily.Lns)
            })
            field = value?.toSet()
        }
    internal var improvementProofShare: Double = 0.5
        set(value) {
            require(value.isFinite() && value in 0.5..1.0)
            field = value
        }
    internal var includeRestartingProof: Boolean = false

    internal var evidenceVerification: PortfolioEvidence? = workers.firstNotNullOfOrNull { it.evidenceModel }?.let {
        val verifier = PortfolioEvidence(it, CandidateVerifier.trusting())
        val binding = workers.firstNotNullOfOrNull { worker -> worker.sharingInvocation }
        if (binding != null && workers.all { worker -> worker.sharingInvocation?.matches(binding) == true }) {
            verifier.bindInvocation(binding)
        }
        verifier
    }

    private val lanes = minOf(lanes, workers.size)

    // The policy shares the run's time between families, not arms; see [remainingShare].
    private val familyCount = workers.distinctBy { it.family }.size

    init {
        require(workers.isNotEmpty()) { "Portfolio must have at least one worker" }
        require(lanes >= 1) { "lanes must be ≥ 1" }
        require(diagnostics == null || lanes == 1) { "diagnostic scheduling requires one lane" }
        require(baseSliceMillis > 0 && maxSliceMillis >= baseSliceMillis) { "invalid slice bounds" }
        require(sliceGrowth.isFinite() && sliceGrowth >= 1.0) { "sliceGrowth must be finite and ≥ 1.0" }
        require(reseedStaleThreshold >= 0) { "reseedStaleThreshold must be ≥ 0" }
        require(phaseRetention in 0.0..1.0) { "phaseRetention must be in [0, 1]" }
        require(baseSliceWork > 0 && maxSliceWork >= baseSliceWork) { "invalid work slice bounds" }
        require(probeSliceMillis > 0) { "probeSliceMillis must be > 0" }
        require(lsInstructionsPerWork > 0.0) { "lsInstructionsPerWork must be > 0" }
        require(minShares.isEmpty() || minShares.size == workers.size) { "minShares must give every arm a share" }
        require(minShares.all { it >= 0.0 } && minShares.sum() <= 1.0) { "minShares must be shares of one run" }
    }

    // The pool every arm shares, when it shares one; the same object reached through any worker.
    private val contributions = workers.firstNotNullOfOrNull { it.sharedPools?.contributions }

    /**
     * Satisfaction: run arms in scheduled segments until one returns a definitive Sat/Unsat, which ends the run.
     * A backtrack arm's [ResumableSolve] is resumed each time it is scheduled; an arm whose handle reaches a verdict
     * that settles nothing, or fails, is retired. Local-search satisfaction walks resume across counted segments.
     */
    override fun solve(cancellation: ExecutionControl): SolveResult = qualify(solveRun(cancellation))

    private fun sourceSemantics(): EffectiveSourceSemantics? {
        val model = workers.firstOrNull()?.evidenceModel ?: return null
        return model.semantics.takeIf {
            workers.all { worker -> worker.evidenceModel?.sameModel(model) == true }
        }
    }

    private fun qualify(result: SolveResult): SolveResult =
        sourceSemantics()?.let { result.withSourceSemantics(it) } ?: result

    private fun qualify(result: MinimizeResult): MinimizeResult =
        sourceSemantics()?.let { result.withSourceSemantics(it) } ?: result

    private fun qualify(result: MinimizeResult.WithSample): MinimizeResult.WithSample =
        sourceSemantics()?.let { result.withSourceSemantics(it) } ?: result

    private fun solveRun(cancellation: ExecutionControl): SolveResult {
        val run = Schedule(cancellation, arrayOfNulls<ResumableSolve>(workers.size))
        lastBooleanProofTasks = 0
        lastBooleanProofCompleted = 0
        lastBooleanProofWork = 0L
        lastBooleanProofProbeWork = 0L
        lastBooleanProofProbeSegments = 0
        lastBooleanProofRetainedProbes = 0
        lastBooleanProofPartitionLiteral = null
        lastBooleanProofDecline = if (disjointBooleanProof) "unsupported-schedule" else "disabled"
        var proofTasks: BooleanProofPortfolio? = null
        if (disjointBooleanProof && lanes == 1 && baseSliceWork == 5000L &&
            maxSliceWork == 150000L && sliceGrowth == 1.5) {
            lastBooleanProofDecline = null
            proofTasks = BooleanProofPortfolio.forWorkers(workers, disjointBooleanProbe,
                nativeOnly = automaticBooleanProof, cancellation = cancellation) {
                lastBooleanProofDecline = it
            }
            proofTasks?.let { run.restrictAvailability(it::available) }
        }
        val verdicts = ArrayList<SolveResult>()
        var decided: SolveResult? = null
        val execution = runCatching {
            run.execute { claim ->
                val arm = claim.arm
                val worker = workers[arm]
                val opening = run.handles[arm] == null
                val armToken = segmentToken(worker, run.token, claim)
                val setup = runTimeSource.markNow()
                val opened = runCatching {
                    run.handles[arm] ?: (proofTasks?.open(arm, armToken) ?: worker.newResumableSolve(armToken))
                        ?.also { run.handles[arm] = it }
                }
                val handle = opened.getOrNull()
                val openingFailure = opened.exceptionOrNull()
                if (opening && (handle != null || openingFailure != null)) {
                    claim.initializationNanos = setup.elapsedNow().inWholeNanoseconds
                    claim.initializationWork = handle?.initialWork
                        ?: (openingFailure as? SearchInitializationCancelled)?.work ?: 0L
                    run.log.initialized(
                        arm,
                        setup.elapsedNow().inWholeMilliseconds,
                        handle?.initialWork ?: (openingFailure as? SearchInitializationCancelled)?.work ?: 0L,
                        openingFailure is SearchInitializationCancelled,
                    )
                }
                val r: SolveResult?
                if (openingFailure == null) run.locked { run.firstQuery(arm) }
                val failure: Throwable?
                val work: Long
                if (openingFailure != null) {
                    r = null
                    failure = openingFailure
                    work = (openingFailure as? SearchInitializationCancelled)?.work ?: 0L
                } else if (handle != null) {
                    val workBefore = handle.work - if (opening) handle.initialWork else 0L
                    val instructionsBefore = if (worker.acceptsInstructionBudget) handle.stats.ls.moves.sum else 0.0
                    val auxiliaryBefore = (handle as? InstructionSlicedSolve)?.auxiliaryWork ?: 0L
                    val outcome = runCatching {
                        val millis = remainingMillis(armToken)
                        if (worker.acceptsInstructionBudget && handle is InstructionSlicedSolve) {
                            handle.runScheduledSlice(
                                run.token, millis, instructionsOf(claim), claim.handleNodes, lsInstructionsPerWork,
                            )
                        } else {
                            handle.runSlice(run.token, millis, claim.handleNodes)
                        }
                    }
                    r = outcome.getOrNull()
                    failure = outcome.exceptionOrNull()
                    work = if (worker.acceptsInstructionBudget) {
                        countedInstructions(
                            claim, handle.stats.ls.moves.sum - instructionsBefore,
                            ((handle as? InstructionSlicedSolve)?.auxiliaryWork ?: 0L) - auxiliaryBefore,
                        )
                    } else {
                        handle.work - workBefore
                    }
                } else {
                    require(diagnostics == null || worker.acceptsInstructionBudget) {
                        "diagnostic scheduling requires a counted or resumable worker: ${worker.label}"
                    }
                    val outcome = runCatching { worker.solve(armToken, instructionsOf(claim)) }
                    r = outcome.getOrNull()
                    failure = outcome.exceptionOrNull()
                    work = countedWork(claim, r?.stats)
                }
                val failed = failure != null && failure !is SearchInitializationCancelled
                // A failing arm leaves the others to answer; an unsound one answered wrongly, so it is quarantined too.
                if (failure is UnsoundnessException) claim.fault = failure.message
                val checkingStarted = runTimeSource.markNow()
                val verification = when (r) {
                    is SolveResult.Sat -> verifyWitness(worker, r.assignment, null)
                    is SolveResult.Unsat -> evidenceVerification?.let { verifier ->
                        worker.evidenceInvocation?.let { invocation ->
                            verifier.proof(worker, EvidenceKind.Infeasible, CompletedEngineResult.Solve(invocation, r))
                        } ?: Verification.Indeterminate("worker completion has no runtime invocation")
                    }
                    else -> null
                }
                claim.verified(verification)
                if (verification != null) claim.checkingNanos += checkingStarted.elapsedNow().inWholeNanoseconds
                claim.closedProof = !claim.indeterminate && claim.fault == null && r is SolveResult.Unsat
                if (!claim.indeterminate && claim.fault == null && r is SolveResult.Sat) {
                    claim.improved = true
                    claim.acceptedIncumbents = 1
                }
                run.locked {
                    run.exits?.solved(arm, r, failure)
                    run.record(
                        claim,
                        handle?.stats ?: (failure as? SearchInitializationCancelled)?.stats ?: r?.stats,
                        cumulative = handle != null,
                        newSearch = opening,
                        work = work,
                        failed = failed,
                        failure = failure,
                        phase = when {
                            openingFailure != null -> "opening"
                            handle != null -> "slice"
                            else -> "one-shot"
                        },
                    )
                    if (claim.fault != null) {
                        run.quarantine(claim)
                        return@locked
                    }
                    if ((r is SolveResult.Sat || r is SolveResult.Unsat) && !claim.indeterminate && decided == null) {
                        decided = r
                        run.finish()
                    }
                    // An arm that threw is retired like one that finished: rescheduling it would only fail again.
                    if (failure != null || (handle != null && r != null) ||
                        (claim.indeterminate && (r is SolveResult.Sat || r is SolveResult.Unsat))
                    ) {
                        r?.let(verdicts::add)
                        run.retire(arm, retirementCause(failure))
                    }
                }
            }
        }
        val cleanup = runCatching { proofTasks?.close() }
        lastBooleanProofTasks = proofTasks?.size ?: 0
        lastBooleanProofCompleted = proofTasks?.completed ?: 0
        lastBooleanProofWork = proofTasks?.work ?: 0L
        lastBooleanProofProbeWork = proofTasks?.probeWork ?: 0L
        lastBooleanProofProbeSegments = proofTasks?.probeSegments ?: 0
        lastBooleanProofRetainedProbes = proofTasks?.retainedProbes ?: 0
        lastBooleanProofPartitionLiteral = proofTasks?.partitionLiteral
        execution.exceptionOrNull()?.let { failure ->
            cleanup.exceptionOrNull()?.takeUnless { it === failure }?.let(failure::addSuppressed)
            throw failure
        }
        cleanup.getOrThrow()
        val stats = run.folded().let { folded ->
            val reportAttempt = disjointBooleanProof && (!automaticBooleanProof || proofTasks != null)
            if (!reportAttempt) folded else folded.copy(portfolio = folded.portfolio.copy(
                booleanProof = folded.portfolio.booleanProof + BooleanProofStats(
                    lastBooleanProofTasks, lastBooleanProofCompleted, lastBooleanProofProbeSegments,
                    lastBooleanProofProbeWork, lastBooleanProofWork, lastBooleanProofDecline,
                    lastBooleanProofRetainedProbes,
                ),
            ))
        }
        return when (val r = decided) {
            is SolveResult.Sat -> r.copy(stats = stats)

            is SolveResult.Unsat -> r.copy(stats = stats)

            else -> if (run.allRetired) {
                SolveResult.Unknown(PortfolioReduction.unsettledReason(
                    verdicts.filterIsInstance<SolveResult.Unknown>().map { it.reason },
                ), stats)
            } else {
                SolveResult.Unknown(when {
                    run.token.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
                    run.workLimitReached -> TerminationReason.BudgetExhausted
                    else -> TerminationReason.Cancelled
                }, stats)
            }
        }
    }

    internal var exactLinearObjective: LinearObjective? = null

    // The gap the complete arms prune against; with it, a proved bound within the gap of the incumbent ends the run.
    private val optimalityGap: OptimalityGap? = workers.firstNotNullOfOrNull { it.optimalityGap }

    // The cross-arm proved objective bound, the same pool through any worker that shares one.
    private val sharedObjectiveBound = workers.firstNotNullOfOrNull { it.sharedPools?.bounds }

    /**
     * Branch-and-bound: run arms in scheduled segments, carrying one shared incumbent. Each segment streams
     * against its arm's own objective representation, sees the shared bound (backtrack prunes on it) and the
     * incumbent assignment (local search warm-starts from it). Complete traversal or a verified shared bound can
     * establish [MinimizeResult.Optimal]; a source refutation yields [MinimizeResult.Infeasible]. Unfinished work
     * retains any incumbent as [MinimizeResult.BestFound]. `onImprovement` fires for strict global improvements,
     * tagged with the producing arm in incumbent installation order.
     */
    override fun minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
    ): MinimizeResult = minimize(cancellation, onImprovement, startup = null)

    internal fun minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        startup: PortfolioStartup?,
    ): MinimizeResult {
        val exact = exactLinearObjective
        return if (exact == null) minimize(cancellation, onImprovement, PortfolioIncumbents.floating(), startup = startup)
        else minimize(cancellation, onImprovement, PortfolioIncumbents.exact(exact), startup = startup)
    }

    internal fun <V> minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck? = null,
        onAccepted: ((AcceptedPortfolioIncumbent<V>) -> Unit)? = null,
        startup: PortfolioStartup? = null,
    ): MinimizeResult = qualify(
        minimizeRun(cancellation, onImprovement, incumbents, terminalCheck, onAccepted, startup),
    )

    @Suppress("TooGenericExceptionCaught")
    private fun <V> minimizeRun(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck?,
        onAccepted: ((AcceptedPortfolioIncumbent<V>) -> Unit)?,
        startup: PortfolioStartup?,
    ): MinimizeResult {
        val run = Schedule(cancellation, arrayOfNulls<ResumableSearch>(workers.size))
        val incumbent = incumbents.exchange
        if (incumbent.current() != null) {
            run.endFeasibilityCoverage()
            run.incumbentImproved()
            run.startImprovementPhase()
            run.incumbentAvailable(incumbent.current()?.version ?: 0)
        }
        val pending = MutableList<Candidate<MinimizeResult.WithSample, V>?>(workers.size) { null }
        val finiteCutoffConsumers = workers.any { it.canonicalIncumbentIsCutoff }
        val start = runTimeSource.markNow()
        val observedCutoffs = arrayOfNulls<Double>(workers.size)
        val staleCredits = DoubleArray(workers.size)
        var callbackFailure: Throwable? = null
        var unbounded: MinimizeResult.Unbounded? = null
        var exhausted = false
        var exhaustionBound = Double.NEGATIVE_INFINITY
        var gapFloor = Double.POSITIVE_INFINITY
        val stopReasons = ArrayList<TerminationReason>()
        var terminalPublished = false
        var acceptedVersion = 0L
        var pendingStartup = startup?.takeIf { lanes == 1 && diagnostics == null }

        // Install a strictly-improving incumbent and credit it to [claim]'s arm. Called under the run's lock, so the
        // check, the callback and the install are one step: concurrent lanes report improvements in the order they
        // installed and never report one a peer already beat.
        fun install(claim: Claim, candidate: Candidate<MinimizeResult.WithSample, V>, startupLabel: String? = null) {
            val r = qualify(candidate.assignment)
            val before = incumbent.current()
            if (!incumbents.isImproving(candidate.objective)) return
            val worker = workers[claim.arm]
            if (incumbent.offer(r.sample, candidate.objective) !is Publication.Installed) return
            if (startupLabel == null) claim.acceptedIncumbents++
            run.endFeasibilityCoverage()
            val cutoffChanged = if (finiteCutoffConsumers && before != null) {
                val previousCutoff = incumbents.bound(before)
                val installedCutoff = incumbents.bound()
                !previousCutoff.isFinite() || !installedCutoff.isFinite() ||
                    previousCutoff.toBits() != installedCutoff.toBits()
            } else true
            run.incumbentImproved(cutoffChanged)
            run.incumbentAvailable(incumbent.current()?.version ?: 0)
            try {
                acceptedVersion++
                onAccepted?.invoke(AcceptedPortfolioIncumbent(acceptedVersion, r.sample, candidate.objective))
                onImprovement?.invoke(AttributedImprovement(startupLabel ?: worker.label,
                    worker.armId, start.elapsedNow(), r))
            } catch (failure: Throwable) {
                callbackFailure = failure
                run.finish()
                throw failure
            }
            if (startupLabel != null) {
                if (before == null) run.startImprovementPhase()
                return
            }
            claim.improved = true
            if (before != null) {
                run.recordAcceptedImprovement(claim)
                if (claim.hadIncumbent || run.pricesAcceptedGains) {
                    val reward = incumbents.gain(before.objective, candidate.objective)
                    run.recordAcceptedGain(claim.arm, reward)
                    if (claim.hadIncumbent) run.ledgerFor(claim.arm).credit(claim.arm, Signal.Improvement, reward)
                }
            } else if (!claim.foundFirst) {
                claim.foundFirst = true
                run.ledgerFor(claim.arm).credit(claim.arm, Signal.FirstSolution, 1.0)
            }
        }

        // Check [claim]'s waiting candidate: refuted, it marks the arm faulty; verified, it goes to [install]. Checked
        // outside the lock: re-deriving a whole assignment is the costly part, and peers need not wait.
        fun check(claim: Claim) {
            val candidate = pending[claim.arm] ?: return
            pending[claim.arm] = null
            val r = candidate.assignment
            if (claim.fault != null || !incumbents.isImproving(candidate.objective)) return
            val started = runTimeSource.markNow()
            val verification = verifyWitness(workers[claim.arm], r.sample, r.objective)
            claim.verified(verification)
            claim.checkingNanos += started.elapsedNow().inWholeNanoseconds
            if (verification !is Verification.Accepted) return
            claim.checked(started.elapsedNow())
            run.locked { install(claim, candidate) }
        }

        // Offer [claim]'s arm's candidate. Re-deriving a whole assignment can cost far more than the search took to
        // find it, and on a model whose incumbents come a millisecond apart a check on each one leaves the arm
        // verifying instead of searching. So the best candidate waits, and is checked once checks have taken no more
        // than [CHECK_SHARE] of the arm's time; whatever still waits is checked as the segment ends.
        fun accept(claim: Claim, r: MinimizeResult.WithSample) {
            if (claim.fault != null) return
            val value = incumbents.valueOf(r) ?: return
            if (!incumbents.isImproving(value)) return
            val waiting = pending[claim.arm]
            if (waiting == null || incumbents.improves(value, waiting.objective)) {
                pending[claim.arm] = Candidate(r, value)
            }
            if (diagnostics != null || claim.checkDue()) check(claim)
        }

        run.execute { claim ->
            val evaluationStarted = runTimeSource.markNow()
            val arm = claim.arm
            val worker = workers[arm]
            claim.hadIncumbent = incumbent.current() != null
            val opening = run.handles[arm] == null
            val armToken = segmentToken(worker, run.token, claim)
            val workerBound = {
                val current = incumbent.current()
                val cutoff = incumbents.bound(current)
                run.exits?.cutoff(arm, cutoff, current?.version ?: 0L)
                observedCutoffs[arm] = cutoff.takeIf(Double::isFinite)
                if (current != null) run.incumbentRead(arm, current.version)
                cutoff
            }
            val setup = runTimeSource.markNow()
            val opened = runCatching {
                run.handles[arm] ?: worker.newResumableSearch(workerBound, armToken, incumbent.current()?.assignment)
                    ?.also { run.handles[arm] = it }
            }
            val handle = opened.getOrNull()
            val pausable = handle as? SlicePausableSearch
            val reservePause = pausable?.let { claim.decisionPause() }
            val checkpoint = pendingStartup?.takeIf {
                pausable != null && reservePause == null &&
                    worker.family == ArmFamily.Backtrack && worker.controlsObjectiveCutoff &&
                    !worker.improvementOnly && !worker.auxiliaryProof
            }
            val openingFailure = opened.exceptionOrNull()
            if (opening && (handle != null || openingFailure != null)) {
                claim.initializationNanos = setup.elapsedNow().inWholeNanoseconds
                claim.initializationWork = handle?.initialWork
                    ?: (openingFailure as? SearchInitializationCancelled)?.work ?: 0L
                run.log.initialized(
                    arm,
                    setup.elapsedNow().inWholeMilliseconds,
                    handle?.initialWork ?: (openingFailure as? SearchInitializationCancelled)?.work ?: 0L,
                    openingFailure is SearchInitializationCancelled,
                )
            }
            claim.preparing = handle?.preparationPending == true
            if (openingFailure == null) run.locked { run.firstQuery(arm) }
            var terminal: MinimizeResult? = null
            var offeredMillis: Long? = null
            val failure: Throwable?
            val work: Long
            if (openingFailure != null) {
                failure = openingFailure
                work = (openingFailure as? SearchInitializationCancelled)?.work ?: 0L
            } else if (handle != null) {
                val workBefore = handle.work - if (opening) handle.initialWork else 0L
                val auxiliaryBefore = (handle as? InstructionSlicedSearch)?.auxiliaryWork ?: 0L
                val instructionsBefore = if (worker.acceptsInstructionBudget) {
                    (handle as? InstructionSlicedSearch)?.chargedInstructions ?: handle.stats.ls.moves.sum.toLong()
                } else {
                    0L
                }
                // A terminal verdict means the arm finished; null means the slice ended with the search paused.
                val outcome = runCatching {
                    worker.withPublicationBatch(run.token) {
                        val millis = remainingMillis(armToken)
                        offeredMillis = millis
                        val startupPause = checkpoint?.let {
                            Cancellation { incumbent.current() != null || it.decisionWorkLeft() == 0L }
                        }
                        val sliceWork = if (checkpoint == null) claim.handleNodes else {
                            val startupLeft = (checkpoint.workLimit - handle.work).coerceAtLeast(0L)
                            if (claim.handleNodes < 0L) startupLeft else minOf(startupLeft, claim.handleNodes)
                        }
                        val pause = reservePause ?: startupPause
                        when {
                            pause != null -> {
                                checkNotNull(pausable).runSliceWithPause(run.token, millis, sliceWork, pause) {
                                    accept(claim, it)
                                }
                            }
                            worker.acceptsInstructionBudget && handle is InstructionSlicedSearch -> {
                                handle.runScheduledSlice(
                                    run.token, millis, instructionsOf(claim), claim.handleNodes, lsInstructionsPerWork,
                                ) { accept(claim, it) }
                            }
                            else -> handle.runSlice(run.token, millis, claim.handleNodes) { accept(claim, it) }
                        }
                    }
                }
                terminal = outcome.getOrNull()
                failure = outcome.exceptionOrNull()
                work = if (worker.acceptsInstructionBudget) {
                    val instructions = (handle as? InstructionSlicedSearch)?.chargedInstructions
                        ?: handle.stats.ls.moves.sum.toLong()
                    countedInstructions(
                        claim, (instructions - instructionsBefore).toDouble(),
                        ((handle as? InstructionSlicedSearch)?.auxiliaryWork ?: 0L) - auxiliaryBefore,
                    )
                } else {
                    handle.work - workBefore
                }
            } else {
                // Local-search segments restart from the shared incumbent, bounded by their own counted work.
                require(diagnostics == null || worker.acceptsInstructionBudget) {
                    "diagnostic scheduling requires a counted or resumable worker: ${worker.label}"
                }
                failure = runCatching {
                    for (r in worker.improvements(
                        workerBound,
                        armToken,
                        warmStart = incumbent.current()?.assignment,
                        maxInstructions = instructionsOf(claim),
                    )) {
                        terminal = r
                        if (r is MinimizeResult.WithSample) accept(claim, r)
                    }
                }.exceptionOrNull()
                work = countedWork(claim, terminal?.stats)
            }
            run.exits?.minimized(arm, terminal, failure)
            callbackFailure?.let { throw it }
            val failed = failure != null && failure !is SearchInitializationCancelled
            if (failure is UnsoundnessException) claim.fault = failure.message
            (terminal as? MinimizeResult.WithSample)?.let { accept(claim, it) }
            check(claim)
            val readyStartup = checkpoint?.takeIf {
                handle != null && terminal == null && failure == null && claim.fault == null && !run.token() &&
                    (incumbent.current() != null || handle.work >= it.workLimit || it.decisionWorkLeft() == 0L)
            }
            if (readyStartup != null) {
                pendingStartup = null
                val started = runTimeSource.markNow()
                val decisions = nodeBudget?.spent
                run.locked { run.beginCheckpoint(claim, started) }
                try {
                    readyStartup.improve(incumbent.current()?.assignment, run.token)?.let { result ->
                        val value = incumbents.valueOf(result)
                        if (value != null) run.locked { install(claim, Candidate(result, value), readyStartup.label) }
                    }
                } finally {
                    claim.checkpointTime = started.elapsedNow()
                    claim.checkpointDecisions = decisions?.let { checkNotNull(nodeBudget).spent - it } ?: 0L
                    run.locked { run.endCheckpoint(claim) }
                }
            }
            val bounded = handle as? GapBoundedSearch
            // Facts any arm learned after a gap prune reach its peers, so every proof is read below the least gap
            // floor of the run.
            val runGapFloor = run.locked {
                bounded?.gapFloor?.let { if (it < gapFloor) gapFloor = it }
                gapFloor
            }
            // A search reporting no proof is credited the pool's gap cutoff; the pool already holds its incumbents.
            val armBound = if (optimalityGap == null) observedCutoffs[arm]
            else PortfolioReduction.armExhaustionBound(bounded?.exhaustionBound,
                optimalityGap.cutoff(incumbents.bound()), runGapFloor)
            val unrestrictedExhaustion = observedCutoffs[arm] == null &&
                worker.family == ArmFamily.Backtrack && !worker.improvementOnly && !worker.auxiliaryProof &&
                worker.permitsSourceProofs && worker.controlsObjectiveCutoff
            if (unrestrictedExhaustion) {
                terminal = when (val completed = terminal) {
                    is MinimizeResult.Unknown -> if (completed.reason == TerminationReason.SearchExhausted &&
                        incumbent.current() == null
                    ) MinimizeResult.Infeasible(stats = completed.stats) else completed
                    is MinimizeResult.BestFound -> if (completed.reason == TerminationReason.SearchExhausted) {
                        MinimizeResult.Optimal(completed.sample, completed.objective, completed.stats,
                            evidence = completed.evidence, semantics = completed.semantics,
                            gapBound = PortfolioReduction.gapBound(optimalityGap, completed.objective,
                                completed.objective, armBound ?: Double.NEGATIVE_INFINITY))
                    } else completed
                    else -> completed
                }
            }
            if (terminal is MinimizeResult.Infeasible && incumbent.current() != null) {
                claim.fault = "claimed infeasibility while the pool holds a verified solution"
            }
            val proofKind = when {
                terminal is MinimizeResult.Unbounded -> EvidenceKind.Unbounded
                terminal is MinimizeResult.Infeasible -> EvidenceKind.Infeasible
                PortfolioReduction.isExhausted(terminal) -> EvidenceKind.Bound
                else -> null
            }
            if (proofKind != null) {
                val checkingStarted = runTimeSource.markNow()
                val completed = terminal?.let { actual ->
                    worker.evidenceInvocation?.let { invocation ->
                        CompletedEngineResult.Minimize(invocation, actual,
                            executionCutoff = armBound?.takeIf(Double::isFinite))
                    }
                }
                claim.verified(evidenceVerification?.let { verifier ->
                    if (completed != null) verifier.proof(worker, proofKind, completed)
                    else Verification.Indeterminate("worker completion has no runtime invocation")
                })
                claim.checkingNanos += checkingStarted.elapsedNow().inWholeNanoseconds
            }
            claim.trialTime = evaluationStarted.elapsedNow() - claim.checkpointTime
            run.locked {
                run.observeContinuation(claim, handle, !opening, work, offeredMillis, terminal, failure)
                val checkingStarted = runTimeSource.markNow()
                val publication = if (!terminalPublished && !failed && claim.fault == null) {
                    terminalCheck?.check(worker, handle)
                } else null
                claim.verified(publication?.verification)
                if (publication != null) claim.checkingNanos += checkingStarted.elapsedNow().inWholeNanoseconds
                claim.closedProof = !claim.indeterminate && claim.fault == null && !failed &&
                    (PortfolioReduction.isExhausted(terminal) || terminal is MinimizeResult.Unbounded ||
                        publication?.verification is Verification.Accepted)
                val stats = handle?.stats ?: (failure as? SearchInitializationCancelled)?.stats ?: terminal?.stats
                run.record(
                    claim,
                    stats,
                    cumulative = handle != null,
                    newSearch = opening,
                    work = work,
                    failed = failed,
                    failure = failure,
                    phase = when {
                        openingFailure != null -> "opening"
                        handle != null -> "slice"
                        else -> "one-shot"
                    },
                )
                if (claim.fault != null) {
                    run.quarantine(claim)
                    return@locked
                }
                if (!terminalPublished && publication?.verification is Verification.Accepted) {
                    try {
                        publication.accepted()
                        terminalPublished = true
                    } catch (failure: Throwable) {
                        callbackFailure = failure
                        run.finish()
                        throw failure
                    }
                    run.finish()
                }
                if (claim.foundFirst) run.startImprovementPhase()
                if (claim.improved && (handle as? ReseedGuard)?.canContinuePreparation == true) {
                    run.continuePreparation(arm)
                }
                if (terminal == null && !failed && (handle as? ReseedGuard)?.incumbentTrialPending == true) {
                    run.continuePreparation(arm)
                }
                if (handle != null && terminal == null && !failed &&
                    (handle.preparationPending ||
                        (worker.family == ArmFamily.LocalSearch && stats?.ls?.moves?.sum == 0.0))
                ) {
                    run.revisitPreparation(arm)
                }
                if (handle != null && (worker.family.observable || worker.restartingSearch) &&
                    terminal == null && !failed && readyStartup == null &&
                    incumbent.current() != null && run.reseedAllowed(arm)
                ) {
                    if (claim.improved) {
                        staleCredits[arm] = 0.0
                    } else if (work > 0L && (handle as? ReseedGuard)?.canReseed != false &&
                        reseedStaleThreshold > 0
                    ) {
                        staleCredits[arm] += if (!claim.whole && worker.family == ArmFamily.Backtrack) {
                            minOf(work.toDouble() / baseSliceWork, 1.0)
                        } else 1.0
                        if (staleCredits[arm] >= reseedStaleThreshold) {
                            val closed = runCatching { run.closeHandle(arm) }
                            closed.onFailure {
                                run.log.failure(arm, it, "close")
                                run.retire(arm, "close-failure")
                            }
                            if (closed.isSuccess) {
                                run.log.reseeded(arm)
                                diagnostics?.onEvent?.invoke(PortfolioEvent.Reseeded(arm))
                            }
                            staleCredits[arm] = 0.0
                        }
                    }
                }
                // A ray proves the model unbounded whatever bound the arm ran under.
                (terminal as? MinimizeResult.Unbounded)?.let {
                    if (!claim.indeterminate) {
                        if (unbounded == null) unbounded = it
                        run.finish()
                    }
                }
                // A clean segment exhaustion ends the run: any incumbent is optimal, else infeasible.
                if (!claim.indeterminate && PortfolioReduction.isExhausted(terminal)) {
                    exhausted = true
                    exhaustionBound = when (val done = terminal) {
                        is MinimizeResult.Optimal -> done.gapBound ?: done.objective
                        else -> armBound ?: Double.NEGATIVE_INFINITY
                    }
                    run.finish()
                }
                // A bound some arm proved within the gap of the pool's incumbent ends the run like an exhaustion.
                val gap = optimalityGap
                val shared = minOf(sharedObjectiveBound?.current() ?: Double.NEGATIVE_INFINITY, gapFloor)
                val upper = incumbents.bound()
                val exactClosed = gap == null && exactLinearObjective != null && upper.isFinite() && shared >= upper
                if (!exhausted && (exactClosed || gap?.closes(upper, shared) == true)) {
                    exhausted = true
                    exhaustionBound = shared
                    run.finish()
                }
                // An arm that threw is retired like one that finished: rescheduling it would only fail again.
                if (failure != null || (handle != null && terminal != null) ||
                    (
                        claim.indeterminate &&
                            (PortfolioReduction.isExhausted(terminal) || terminal is MinimizeResult.Unbounded)
                        )
                ) {
                    when (val stopped = terminal) {
                        is MinimizeResult.Unknown -> stopReasons.add(stopped.reason)
                        is MinimizeResult.BestFound -> stopReasons.add(stopped.reason)
                        else -> Unit
                    }
                    run.retire(arm, retirementCause(failure))
                }
            }
        }
        val stats = run.folded()
        unbounded?.let { return it.copy(stats = stats) }
        // ExecutionControl or retirement stopped a still-open search: keep the incumbent (BestFound) or report Unknown.
        val reason = when {
            run.allRetired -> PortfolioReduction.unsettledReason(stopReasons)
            run.token.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
            run.workLimitReached -> TerminationReason.BudgetExhausted
            else -> TerminationReason.Cancelled
        }
        val standing = incumbents.projected()
        val shared = sharedObjectiveBound?.current() ?: Double.NEGATIVE_INFINITY
        val proved = minOf(maxOf(exhaustionBound, shared), gapFloor)
        val gapBound = standing?.let {
            PortfolioReduction.gapBound(optimalityGap, it.objective, incumbents.bound(), proved)
        }
        return PortfolioReduction.terminal(standing, dirty = !exhausted, reason, stats, gapBound)
    }

    private fun verifyWitness(worker: PortfolioWorker, sample: Sample, value: Double?): Verification<Sample, Double?> {
        evidenceVerification?.let { return it.witness(worker, sample, value) }
        val reason = witnessCheck?.refute(sample, value)
        return if (reason == null) Verification.Accepted(Candidate(sample, value)) else Verification.Rejected(reason)
    }

    private data class DecisionContinuation(
        val arm: Int,
        val search: ResumableSearch,
        val ceiling: Long,
        val decisionsPerWork: Double,
    ) {
        fun decisionDemand(work: Long): Long = minOf(ceiling, ceil(work * decisionsPerWork).toLong())
    }

    // A whole segment is the arm's share of the entire solve, run on a lane of its own until the run ends.
    private inner class Claim(
        val arm: Int,
        val probing: Boolean,
        val sliceMillis: Long,
        val sliceWork: Long,
        val whole: Boolean = false,
        val probeFraction: Double = 1.0,
        val preparationRevisit: Boolean = false,
        val segment: Long = 0L,
        private val decisionReserve: Long? = null,
    ) {
        // A negative allowance leaves the bound to the run's token.
        val handleNodes: Long get() = if (whole) -1L else sliceWork

        fun decisionPause(): Cancellation? {
            val reserve = decisionReserve ?: return null
            val budget = checkNotNull(nodeBudget)
            return Cancellation { budget.decisionsLeft() <= reserve }
        }

        val started = runTimeSource.markNow()
        var checkpointTime = Duration.ZERO
        var checkpointDecisions = 0L
        fun armElapsed(): Duration = (started.elapsedNow() - checkpointTime).coerceAtLeast(Duration.ZERO)

        var indeterminate = false
        var verificationWork = 0L
            private set
        var checkingNanos = 0L
        var closedProof = false
        var acceptedIncumbents = 0L
        var initializationNanos = 0L
        var initializationWork = 0L
        var selectedPhase = PortfolioPhase.FEASIBILITY
        var includesWorkRepayment = false
        var decisionStart = 0L
        var continuationCeiling = 0L

        fun verified(verdict: Verification<*, *>?) {
            if (verdict != null && verificationWork < Long.MAX_VALUE) verificationWork++
            when (verdict) {
                is Verification.Rejected -> fault = "claimed evidence the problem refutes: ${verdict.reason}"
                is Verification.Indeterminate -> indeterminate = true
                else -> Unit
            }
        }

        var hadIncumbent = false
        var preparing = false
        var trialTime = Duration.ZERO
        var improved = false
        var foundFirst = false

        // Why the segment's claim was refuted, when it was; the arm is quarantined as the segment settles.
        var fault: String? = null

        private var nextCheck = runTimeSource.markNow()

        fun checkDue(): Boolean = nextCheck.hasPassedNow()

        // Defers the next check until checking has used no more than CHECK_SHARE of the time.
        fun checked(cost: Duration) {
            nextCheck = runTimeSource.markNow() + cost * ((1.0 - CHECK_SHARE) / CHECK_SHARE)
        }
    }

    // The state one `solve` or `minimize` call shares across its lanes. Everything but the handles is touched under
    // locked; a handle is advanced only by the lane holding its arm; preparation hints are read only while the arm
    // is idle.
    @Suppress("TooGenericExceptionCaught")
    private inner class Schedule<H : AutoCloseable>(cancellation: ExecutionControl, val handles: Array<H?>) {
        private val scopedReward = if (rewardPolicy is SourceRateReward)
            rewardPolicy.fresh(workers.map { it.family }) else rewardPolicy
        val pricesAcceptedGains: Boolean get() = scopedReward is SourceRateReward

        fun recordAcceptedGain(arm: Int, gain: Double) {
            (scopedReward as? SourceRateReward)?.recordAcceptedGain(arm, gain)
        }
        private var availability: ((Int) -> Boolean)? = null
        private val earlyCoreTrials = workers.indices.filter { workers[it].earlyCoreTrial }
        private val observedContinuations = if (onProgress == null) null else BooleanArray(workers.size)
        val exits = if (workerExitReporting) onProgress?.let { PortfolioExitObservations(workers.size) } else null

        @Suppress("LongParameterList")
        fun observeContinuation(
            claim: Claim, handle: ResumableSearch?, retained: Boolean, work: Long, offeredMillis: Long?,
            terminal: MinimizeResult?, failure: Throwable?,
        ) {
            val observer = onProgress ?: return
            val observed = checkNotNull(observedContinuations)
            if (claim.selectedPhase != PortfolioPhase.IMPROVEMENT || observed[claim.arm]) return
            observed[claim.arm] = true
            val repaid = (handle as? SliceWorkAccounting)?.repaidWork
            val outcome = when {
                failure != null -> "failed"
                terminal is MinimizeResult.BestFound -> "terminal:${terminal.reason}"
                terminal is MinimizeResult.Unknown -> "terminal:${terminal.reason}"
                terminal != null -> "terminal"
                else -> "paused"
            }
            observer(PortfolioEvent.Continuation(claim.segment, claim.arm, workers[claim.arm].label,
                retained, work, offeredMillis, claim.handleNodes, repaid, remainingMillis(token),
                handle?.isDone, outcome))
        }

        fun restrictAvailability(available: (Int) -> Boolean) {
            availability = available
        }
        private val started = runTimeSource.markNow()
        private val epoch = invocationStarted ?: started
        private val lock = Mutex(concurrent = lanes > 1)
        private val stopped = AtomicBoolean(false)

        private val external = if (diagnostics == null) cancellation else object : ExecutionControl() {
            override val workScheduled: Boolean = true
            override fun isCancelled(): Boolean = cancellation()
            override val accounting get() = cancellation.accounting
            override val admission get() = admissionFrom(cancellation)
        }
        val token: ExecutionControl = external.alsoStoppedBy(stopped)
        private val earnable = workers.map { it.signals }
        val ledger = RewardLedger(workers.size) { arm, signal ->
            !workers[arm].auxiliaryProof && signal in earnable[arm]
        }
        private val proofLedger = if (workers.any { it.auxiliaryProof }) {
            RewardLedger(workers.size) { arm, signal -> workers[arm].auxiliaryProof && signal in earnable[arm] }
        } else null

        fun ledgerFor(arm: Int): RewardLedger = if (workers[arm].auxiliaryProof) checkNotNull(proofLedger) else ledger
        private val proofProgress = proofLedger?.let { ProgressCredit(workers.size) }
        private val progress = ProgressCredit(workers.size)
        val log = ScheduleLog(workers)
        private val progressLog = log.progress
        private val queried = BooleanArray(workers.size)
        private val recorded = BooleanArray(workers.size)
        private val readVersions = LongArray(workers.size) { -1L }
        private var initialIncumbentVersion = 0L
        private var incumbentAvailabilityObserved = false
        private var executing = false

        fun incumbentRead(arm: Int, version: Long) {
            // One lane owns a worker's reads; unchanged cutoff polling need not acquire the scheduler lock.
            if (readVersions[arm] != version) locked {
                lifecycle(arm, PortfolioLifecycleKind.INCUMBENT_READ, version)
            }
        }

        fun lifecycle(arm: Int, kind: PortfolioLifecycleKind, version: Long = 0) {
            if (kind == PortfolioLifecycleKind.INCUMBENT_READ) {
                if (version == readVersions[arm]) return
                readVersions[arm] = version
            }
            val nanos = epoch.elapsedNow().inWholeNanoseconds
            progressLog.observe(arm, kind, nanos)
            val observedVersion = if (version == 0L &&
                (kind == PortfolioLifecycleKind.INCUMBENT_IMPORTED || kind == PortfolioLifecycleKind.INCUMBENT_CONSUMED)
            ) readVersions[arm].coerceAtLeast(0L) else version
            onProgress?.invoke(PortfolioEvent.Lifecycle(arm, workers[arm].label, kind, nanos, observedVersion))
        }

        fun firstQuery(arm: Int) {
            if (queried[arm]) return
            queried[arm] = true
            lifecycle(arm, PortfolioLifecycleKind.FIRST_QUERY)
        }

        fun incumbentAvailable(version: Long) {
            if (!executing) {
                initialIncumbentVersion = version
                return
            }
            if (incumbentAvailabilityObserved && onProgress == null) return
            incumbentAvailabilityObserved = true
            for (arm in workers.indices) {
                if (!retired[arm]) {
                    lifecycle(arm, PortfolioLifecycleKind.INCUMBENT_AVAILABLE, version)
                }
            }
        }

        private val completedStats = arrayOfNulls<SolveStats>(workers.size)
        private val liveStats = arrayOfNulls<SolveStats>(workers.size)
        private val busy = BooleanArray(workers.size)
        private val retired = BooleanArray(workers.size)
        private val firstWitnessArms = workers.indices.filter { workers[it].firstWitnessOnly }
        private var remaining = workers.size
        private val probed = BooleanArray(workers.size)
        private val initialHeuristics = initialHeuristicArms.toSet()
        private val heuristicTargets = initialHeuristicTargets?.toSet()
        private val heuristicSampleWork = if (initialHeuristics.isEmpty()) LongArray(0) else LongArray(workers.size)
        private var heuristicSampled = initialHeuristics.isEmpty()
        private var heuristicSampleCompletion: Long? = null

        init {
            require(heuristicTargets == null || heuristicTargets.none { it in initialHeuristics })
        }

        private val productive = BooleanArray(workers.size)
        private val trialStarted = BooleanArray(workers.size)
        private val trialPreparationTime = Array(workers.size) { Duration.ZERO }
        private val preparationTimeLimit = baseSliceMillis.milliseconds * AUXILIARY_PREPARATION_ALLOWANCES
        private val trialSearchWork = LongArray(workers.size)
        private val trialPreparationWork = LongArray(workers.size)
        private val trialSearchTime = Array(workers.size) { Duration.ZERO }
        private val trialTimeLimit = baseSliceMillis.milliseconds * AUXILIARY_SEARCH_TIME_ALLOWANCES
        private val trialWorkLimit = maxSliceWork.coerceAtMost(Long.MAX_VALUE / AUXILIARY_SEARCH_WORK_ALLOWANCES) *
            AUXILIARY_SEARCH_WORK_ALLOWANCES
        private val preparationRevisits = BooleanArray(workers.size)
        private var continuingPreparation = -1
        private var nextPreparationArm = 0

        private val armNanos = LongArray(workers.size)
        private val activeSince = arrayOfNulls<TimeMark>(workers.size)
        private var checkpointArm = -1
        private var checkpointStarted: TimeMark? = null
        private val armWork = DoubleArray(workers.size)
        private val siblingWork = LongArray(workers.size)

        // The bounded early trial needs initial coverage once, across incumbent and proof-slice accounting resets.
        private val initialCoreCoverage = LongArray(workers.size)
        private var proofStarted = false
        private var totalNanos = 0L
        private var chargedWork = 0L
        private var segmentIndex = 0L
        private var numericalContinuationArm: Int? = null
        private var numericalContinuationEligibleAt = Long.MAX_VALUE
        private var numericalContinuationQueued = false
        private var numericalContinuationOffered = false
        private var numericalContinuationSatisfiedOrdinarily = false
        private var slice = baseSliceMillis
        private var sliceWork = baseSliceWork
        private val families = FamilyPolicy(bandit.random, profile?.let(FamilyPrior::of) ?: FamilyPrior.UNIFORM)
        private var improving = false
        private var feasibilityComplete = false
        private var hasAcceptedImprovement = false
        private var incumbentElapsed: DoubleArray? = null
        private var cutoffElapsed: DoubleArray? = null

        private val continuationBudget = nodeBudget.takeIf { lanes == 1 && diagnostics == null }
        private var decisionContinuation: DecisionContinuation? = null

        fun recordAcceptedImprovement(claim: Claim) {
            hasAcceptedImprovement = true
            val budget = continuationBudget ?: return
            decisionContinuation = null
            claim.continuationCeiling = (budget.decisionsLeft() * (1.0 - improvementProofShare)).toLong()
        }

        private fun recordDecisionContinuation(claim: Claim, work: Long) {
            if (claim.continuationCeiling <= 0L || work <= 0L || claim.fault != null) return
            val worker = workers[claim.arm]
            if (worker.family != ArmFamily.Backtrack || worker.auxiliaryProof) return
            val search = handles[claim.arm] as? SlicePausableSearch ?: return
            val budget = checkNotNull(continuationBudget)
            val decisions = budget.spent - claim.decisionStart - claim.checkpointDecisions
            if (search.isDone || decisions <= work - decisions) return
            val ceiling = if (claim.checkpointDecisions == 0L) claim.continuationCeiling else
                minOf(claim.continuationCeiling, (budget.decisionsLeft() * (1.0 - improvementProofShare)).toLong())
            if (ceiling > 0L) {
                decisionContinuation = DecisionContinuation(claim.arm, search, ceiling, decisions.toDouble() / work)
            }
        }

        fun endFeasibilityCoverage() {
            feasibilityComplete = true
        }

        fun incumbentImproved(cutoffChanged: Boolean = true) {
            val elapsed = DoubleArray(workers.size) { elapsedNanos(it) }
            incumbentElapsed = elapsed
            if (cutoffChanged || cutoffElapsed == null) cutoffElapsed = elapsed
        }

        private fun elapsedNanos(arm: Int): Double {
            if (diagnostics != null) return armWork[arm]
            val active = activeSince[arm]?.elapsedNow() ?: Duration.ZERO
            val excluded = if (arm == checkpointArm) checkpointStarted?.elapsedNow() ?: Duration.ZERO else Duration.ZERO
            return armNanos[arm].toDouble() + (active - excluded).coerceAtLeast(Duration.ZERO).inWholeNanoseconds
        }

        val allRetired: Boolean get() = remaining == 0
        val workLimitReached: Boolean get() = diagnostics?.let { chargedWork >= it.workLimit } == true

        fun continuePreparation(arm: Int) {
            continuingPreparation = arm
        }

        fun reseedAllowed(arm: Int): Boolean = !retired[arm] &&
            !(feasibilityComplete && workers[arm].firstWitnessOnly) &&
            !(improving && arm in incumbentProbeArms && !productive[arm])

        fun revisitPreparation(arm: Int) {
            if (!improving) preparationRevisits[arm] = true
        }

        fun <T> locked(action: () -> T): T = lock.withLock { action() }

        // Every lane stops at its next poll and claims nothing more.
        fun finish() = stopped.store(true)

        // Rethrows the first failure a lane hit after closing every open handle, a close failure suppressed into it.
        fun execute(segment: (Claim) -> Unit) {
            val execution = runCatching {
                for ((arm, worker) in workers.withIndex()) {
                    worker.onLifecycle = { kind, version ->
                        if (kind == PortfolioLifecycleKind.INCUMBENT_READ) incumbentRead(arm, version)
                        else locked { lifecycle(arm, kind, version) }
                    }
                    onProgress?.invoke(PortfolioEvent.Lifecycle(arm, worker.label, PortfolioLifecycleKind.CREATED,
                        worker.createdNanos, 0))
                }
                executing = true
                if (initialIncumbentVersion > 0) incumbentAvailable(initialIncumbentVersion)
                diagnostics?.onEvent?.invoke(PortfolioEvent.Started(diagnostics.seed, diagnostics.workLimit))
                for ((arm, worker) in workers.withIndex()) {
                    if (diagnostics != null) {
                        worker.sharingMeter?.onImport = { channel, cursor, count ->
                            diagnostics.onEvent(PortfolioEvent.Imported(arm, channel, cursor, count))
                        }
                    }
                }
                parallelRun(List(lanes) { index -> { lane(index, segment) } })
                laneFailure?.let { throw it }
            }
            val primary = execution.exceptionOrNull()
            val cleanup = runCatching { closeAll(primary) }
            val failure = primary ?: cleanup.exceptionOrNull()
            for (worker in workers) {
                worker.sharingMeter?.onImport = null
                worker.onLifecycle = null
            }
            val finished = PortfolioEvent.Finished(when {
                failure != null -> "failure"
                stopped.load() && remaining > 0 -> "completed"
                remaining == 0 -> "retired"
                workLimitReached -> "work-limit"
                else -> "external-stop"
            }, chargedWork)
            val notification = runCatching {
                diagnostics?.onEvent?.invoke(finished)
                onProgress?.invoke(finished)
            }
            if (failure != null) {
                notification.exceptionOrNull()?.takeUnless { it === failure }?.let(failure::addSuppressed)
                throw failure
            }
            notification.getOrThrow()
        }

        // The first failure any lane hit; it ends the run and is rethrown once every lane has joined.
        private var laneFailure: Throwable? = null

        // Never throws: a native lane cannot hand an exception back, so a failure is recorded for execute to rethrow.
        private fun lane(index: Int, segment: (Claim) -> Unit) {
            try {
                while (!token() && (diagnostics == null || chargedWork < diagnostics.workLimit)) {
                    val claim = claim(index) ?: break
                    val started = runTimeSource.markNow()
                    try {
                        segment(claim)
                    } finally {
                        val spent = (started.elapsedNow() - claim.checkpointTime).coerceAtLeast(Duration.ZERO)
                            .inWholeNanoseconds
                        locked {
                            busy[claim.arm] = false
                            activeSince[claim.arm] = null
                            armNanos[claim.arm] += spent
                            progressLog.active(claim.arm, spent)
                            totalNanos += spent
                        }
                    }
                }
            } catch (failure: Throwable) {
                locked { if (laneFailure == null) laneFailure = failure }
                finish()
            }
        }

        // With a lane for every arm, each lane keeps its own arm. Otherwise every arm first runs one base slice in
        // order, early core trials before heuristic probes, and the policy then picks among free arms. Improvement
        // variants are admitted at the first incumbent, or when the initial pool retires.
        private fun claim(lane: Int): Claim? = locked {
            if (feasibilityComplete) {
                for (arm in firstWitnessArms) if (!busy[arm]) retire(arm, "first-witness")
            }
            if (remaining == 0) return@locked null
            val dedicated = diagnostics == null && lanes == workers.size && workers.none {
                it.startAfterIncumbent || it.startAfterAcceptedImprovement
            }
            val available = eligibleArms().let { arms -> availability?.let { arms.filter(it) } ?: arms }
            val eligible = initialHeuristicEligibility(available)
            val earlyCore = if (dedicated) null else earlyCoreTrials.firstOrNull {
                it in eligible && !busy[it] && !retired[it]
            }
            val probe = if (dedicated) null else eligible.filter { !probed[it] && !busy[it] && !retired[it] }
                .let { candidates ->
                    if (initialProbeRanks.isEmpty()) {
                        candidates.minByOrNull { if (workers[it].auxiliaryProof) 1 else 0 }
                    } else {
                        candidates.minWithOrNull(compareBy<Int> { if (workers[it].auxiliaryProof) 1 else 0 }
                            .thenBy { initialProbeRanks[it] })
                    }
                }
            val unprobed = eligible.any { !probed[it] && !retired[it] }
            val revisit = if (dedicated || earlyCore != null || improving || unprobed) {
                null
            } else {
                eligible.filter { preparationRevisits[it] && !busy[it] && !retired[it] }
                    .minByOrNull { (it - nextPreparationArm + workers.size) % workers.size }
            }
            val owed = if (dedicated || earlyCore != null || probe != null) null
            else owedArm(eligible) ?: owedCompleteArm(eligible)
            val priority = when {
                dedicated -> lane

                earlyCore != null -> earlyCore

                probe != null -> probe

                owed != null -> owed

                revisit != null -> revisit

                else -> priorityPick(eligible)
            }
            val continuation = if (priority != null) null else decisionContinuation?.takeIf {
                it.arm in eligible && !retired[it.arm] && !busy[it.arm] && handles[it.arm] === it.search
            }
            val resumptionWork = grow(sliceWork, maxSliceWork)
            val reserve = continuation?.decisionDemand(resumptionWork)
            val funded = reserve != null && checkNotNull(continuationBudget).decisionsLeft() <= reserve
            val arm = priority ?: (if (funded) continuation.arm else null) ?: policyPick(eligible)
            if (arm < 0 || retired[arm] || busy[arm]) return@locked null
            if (decisionContinuation?.arm == arm) decisionContinuation = null
            if (arm == numericalContinuationArm) {
                numericalContinuationArm = null
                numericalContinuationSatisfiedOrdinarily = !numericalContinuationOffered
            }
            val initialProbe = !dedicated && !probed[arm]
            if (initialProbe) probed[arm] = true
            val revisiting = !dedicated && !improving && earlyCore == null && probe == null && preparationRevisits[arm]
            if (revisiting) {
                preparationRevisits[arm] = false
                nextPreparationArm = (arm + 1) % workers.size
            }
            val auxiliary = improving && arm in incumbentProbeArms && !productive[arm]
            val probing = initialProbe || (auxiliary && !trialStarted[arm])
            val fundedCoverage = fundedCore() != null && isCoreCoverageWorker(arm)
            val baseAllowance = probing || revisiting || workers[arm].auxiliaryProof || fundedCoverage
            val continuingCore = workers[arm].auxiliaryProof &&
                (liveStats[arm]?.coreGuided?.continuationGrants ?: 0L) > 0L
            val twiceBase = saturatedAdd(baseSliceWork, baseSliceWork)
            val continuationWork = minOf(maxSliceWork, saturatedAdd(twiceBase, twiceBase))
            val ordinaryAllowance = when {
                continuingCore -> maxOf(sliceWork, continuationWork)
                baseAllowance -> baseSliceWork
                funded -> resumptionWork
                else -> sliceWork
            }
            val allowance = if (diagnostics == null) ordinaryAllowance else
                minOf(ordinaryAllowance, diagnostics.workLimit - chargedWork)
            val time = if (baseAllowance && !continuingCore) baseSliceMillis else slice
            val remainingTime = if ((handles[arm] as? ResumableSearch)?.preparationPending != false) {
                preparationTimeLimit - trialPreparationTime[arm]
            } else trialTimeLimit - trialSearchTime[arm]
            busy[arm] = true
            activeSince[arm] = runTimeSource.markNow()
            Claim(
                arm,
                probing,
                if (auxiliary) minOf(time, remainingTime.inWholeMilliseconds.coerceAtLeast(1L)) else time,
                if (auxiliary) minOf(allowance, trialWorkLimit - trialSearchWork[arm]) else allowance,
                whole = dedicated,
                probeFraction = if (probing) initialProbeFraction(arm,
                    available.filter { !workers[it].auxiliaryProof }, initialProbeWeights) else 1.0,
                preparationRevisit = revisiting,
                segment = segmentIndex++,
                decisionReserve = reserve?.takeIf { arm != continuation.arm },
            ).also { claim ->
                claim.decisionStart = continuationBudget?.spent ?: 0L
                claim.selectedPhase = if (feasibilityComplete) PortfolioPhase.IMPROVEMENT
                else PortfolioPhase.FEASIBILITY
                diagnostics?.onEvent?.invoke(PortfolioEvent.Selected(claim.segment, arm, workers[arm].label,
                    claim.sliceWork))
            }
        }

        fun beginCheckpoint(claim: Claim, started: TimeMark) {
            checkpointArm = claim.arm
            checkpointStarted = started
        }

        fun endCheckpoint(claim: Claim) {
            activeSince[claim.arm] = activeSince[claim.arm]?.plus(claim.checkpointTime)
            checkpointArm = -1
            checkpointStarted = null
        }

        private fun fundedCore(): Int? = if (lanes != 1 || diagnostics != null) null else workers.indices.firstOrNull {
            !retired[it] && workers[it].auxiliaryProof &&
                (liveStats[it]?.coreGuided?.continuationGrants ?: 0L) > 0L
        }

        private fun isCoreCoverageWorker(arm: Int): Boolean = workers[arm].family == ArmFamily.Backtrack &&
            !workers[arm].auxiliaryProof && !workers[arm].improvementOnly

        private fun initialHeuristicEligibility(eligible: List<Int>): List<Int> {
            if (heuristicSampled || diagnostics != null || lanes != 1) return eligible
            val first = eligible.firstOrNull { it in initialHeuristics && !retired[it] } ?: return eligible
            val targets = heuristicTargets
            return if (targets == null) eligible.filter { it !in initialHeuristics || it == first }
            else eligible.filter { it !in targets }
        }

        private fun eligibleArms(): List<Int> {
            val available = workers.indices.filter {
                (!workers[it].startAfterIncumbent || feasibilityComplete) &&
                    (!workers[it].startAfterAcceptedImprovement || hasAcceptedImprovement)
            }
            val first = available.filter { !workers[it].improvementOnly }
            val eligible = if (improving || first.all { retired[it] }) available else first
            val complete = first.filter(::isCoreCoverageWorker)
            val covered = if (proofStarted) {
                val active = complete.filter { !retired[it] }
                var needed = active.fold(0L) { work, _ -> work + minOf(baseSliceWork, Long.MAX_VALUE - work) }
                for (arm in active) needed -= minOf(needed, siblingWork[arm])
                needed == 0L
            } else complete.all { retired[it] || siblingWork[it] >= baseSliceWork }
            val earlyCovered = complete.all { retired[it] || initialCoreCoverage[it] >= baseSliceWork }
            return if (covered) eligible else eligible.filter {
                !workers[it].auxiliaryProof || (earlyCovered &&
                    (workers[it].earlyCoreTrial || (!proofStarted && workers[it].retainInitialProofCoverage)))
            }
        }

        private fun priorityPick(eligibleArms: List<Int>): Int? {
            owedArm(eligibleArms)?.let { return it }
            owedCompleteArm(eligibleArms)?.let { return it }
            val funded = fundedCore()
            if (funded != null && funded !in eligibleArms) {
                eligibleArms.filter {
                    isCoreCoverageWorker(it) && !busy[it] && !retired[it]
                }.minByOrNull { armWork[it] }?.let { return it }
            }
            eligibleArms.firstOrNull {
                workers[it].auxiliaryProof && !busy[it] && !retired[it]
            }?.let { return it }
            if (improving) {
                eligibleArms.firstOrNull {
                    it in incumbentProbeArms && trialStarted[it] && !productive[it] && !busy[it] && !retired[it]
                }?.let { return it }
            }
            owedProofArm(eligibleArms)?.let { return it }
            val preparing = continuingPreparation
            if (preparing >= 0 && !busy[preparing]) {
                if (!retired[preparing] && preparing in eligibleArms &&
                    (handles[preparing] as? ReseedGuard)?.let {
                        it.canContinuePreparation || it.incumbentTrialPending
                    } == true
                ) return preparing
                continuingPreparation = -1
            }
            val continuation = numericalContinuationArm
            if (continuation != null && segmentIndex >= numericalContinuationEligibleAt &&
                continuation in eligibleArms && !busy[continuation] && !retired[continuation]
            ) {
                numericalContinuationOffered = true
                return continuation
            }
            return null
        }

        private fun policyPick(eligibleArms: List<Int>): Int {
            val free = eligibleArms.filter { !busy[it] && !retired[it] }
            if (free.isEmpty()) return -1
            val present = free.mapTo(LinkedHashSet()) { policyFamily(it) }
            val eligible = if (improving) present else present.filter { it != ArmFamily.Lns }.ifEmpty { present }
            val family = families.choose(eligible)
            val candidates = free.filter { policyFamily(it) == family }
            // Complete-search progress can remain invisible until a leaf; shared deductions do not
            // establish which search will reach the first witness.
            if (!improving && !family.observable) return candidates.minBy { armWork[it] }
            return armAmong(candidates)
        }

        private fun owedProofArm(eligibleArms: List<Int>): Int? {
            val baseline = incumbentElapsed ?: return null
            val active = eligibleArms.filter { !retired[it] && !workers[it].auxiliaryProof }
            val complete = active.filter {
                val worker = workers[it]
                worker.family == ArmFamily.Backtrack && (!worker.restartingSearch || includeRestartingProof) &&
                    !worker.improvementOnly && worker.permitsSourceProofs && handles[it] is ResumableSearch &&
                    !(it in incumbentProbeArms && !productive[it])
            }
            val free = complete.filter { !busy[it] }
            if (free.isEmpty()) return null
            val elapsed = active.associateWith { (elapsedNanos(it) - baseline[it]).coerceAtLeast(0.0) }
            val total = elapsed.values.sum()
            val cutoffBaseline = cutoffElapsed ?: baseline
            if (cutoffBaseline === baseline) {
                val owed = total * improvementProofShare / complete.size
                return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
            }
            val cutoffTime = active.associateWith {
                (elapsedNanos(it) - cutoffBaseline[it]).coerceAtLeast(0.0)
            }
            val cutoffTotal = cutoffTime.values.sum()
            // Retained exhaustive traversal can close a proof without earning a progress signal.
            // Fund it throughout the incumbent epoch so a long competing segment cannot consume its catch-up time.
            val debt = free.associateWith { arm ->
                val boundOnly = workers[arm].canonicalIncumbentIsCutoff
                val available = if (boundOnly) cutoffTotal else total
                val spent = (if (boundOnly) cutoffTime else elapsed).getValue(arm)
                available * improvementProofShare / complete.size - spent
            }
            return free.maxBy { debt.getValue(it) }.takeIf { debt.getValue(it) > 0.0 }
        }

        private fun owedCompleteArm(eligibleArms: List<Int>): Int? {
            if (feasibilityComplete) return null
            val active = eligibleArms.filter { !retired[it] && !workers[it].auxiliaryProof }
            val complete = active.filter { workers[it].family == ArmFamily.Backtrack }
            val free = complete.filter { !busy[it] }
            if (free.isEmpty()) return null
            val elapsed = active.associateWith { elapsedNanos(it) }
            // LNS and local search count as one feasibility family: an LNS bootstrap competes within local search.
            val activeFamilyCount = active.map {
                if (workers[it].family.observable) ArmFamily.LocalSearch else ArmFamily.Backtrack
            }.distinct().size
            val lag = if (diagnostics != null) baseSliceWork else baseSliceMillis.milliseconds.inWholeNanoseconds
            val covered = (elapsed.values.sum() - lag).coerceAtLeast(0.0)
            val owed = covered / activeFamilyCount / complete.size
            return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
        }

        private fun policyFamily(arm: Int): ArmFamily {
            val family = workers[arm].family
            return if (!improving && family == ArmFamily.Lns &&
                (handles[arm] as? IncumbentBootstrapSearch)?.bootstrapPending == true
            ) {
                ArmFamily.LocalSearch
            } else {
                family
            }
        }

        // A policy that cannot be restricted to candidates is asked until it names one of them.
        private fun armAmong(candidates: List<Int>): Int {
            (bandit as? DiscountedThompson)?.let { return it.chooseAmong(candidates) }
            repeat(workers.size) {
                val chosen = bandit.choose()
                if (chosen in candidates) return chosen
            }
            return candidates.first()
        }

        // Call under locked.
        fun startImprovementPhase() {
            improving = true
            ledger.resetPhase()
            proofLedger?.resetPhase()
            (bandit as? DiscountedThompson)?.fade(phaseRetention)
            if ((scopedReward as? SourceRateReward)?.priceFamilies == true) families.fade(phaseRetention)
        }

        private fun owedArm(eligibleArms: List<Int>): Int? {
            if (minShares.isEmpty() || (improving && reserveBeforeIncumbentOnly)) return null
            var owed: Int? = null
            var deficit = 0.0
            for (arm in eligibleArms) {
                if (busy[arm] || retired[arm]) continue
                val short = if (diagnostics != null) minShares[arm] * chargedWork - armWork[arm]
                else minShares[arm] * totalNanos - armNanos[arm]
                if (short > deficit) {
                    owed = arm
                    deficit = short
                }
            }
            return owed
        }

        // A segment weighs the share of its slice it spent, so one cut short by a verdict counts as less evidence;
        // a failed segment earns nothing and weighs a full one. Call under locked.
        @Suppress("LongParameterList")
        fun record(
            claim: Claim,
            stats: SolveStats?,
            cumulative: Boolean,
            newSearch: Boolean,
            work: Long,
            failed: Boolean,
            failure: Throwable?,
            phase: String,
        ) {
            val arm = claim.arm
            val account = ledgerFor(arm)
            if (!heuristicSampled && arm in initialHeuristics) {
                heuristicSampleWork[arm] += minOf(work.coerceAtLeast(0L), Long.MAX_VALUE - heuristicSampleWork[arm])
                if (!failed && claim.fault == null && failure !is SearchInitializationCancelled &&
                    heuristicSampleWork[arm] >= baseSliceWork) {
                    heuristicSampled = true
                    heuristicSampleCompletion = epoch.elapsedNow().inWholeNanoseconds
                }
            }
            if (claim.closedProof) account.credit(arm, Signal.ProofClosure, 1.0)
            siblingWork[arm] += minOf(work.coerceAtLeast(0L), Long.MAX_VALUE - siblingWork[arm])
            initialCoreCoverage[arm] += minOf(work.coerceAtLeast(0L), Long.MAX_VALUE - initialCoreCoverage[arm])
            val proofWork = workers[arm].auxiliaryProof && work > 0L
            if ((!proofStarted && claim.improved) || proofWork) siblingWork.fill(0L)
            if (proofWork) proofStarted = true
            val searchCharge = if (work > 0L || claim.includesWorkRepayment) work else claim.sliceWork
            val checking = if (diagnostics != null) claim.verificationWork else 0L
            val charge = searchCharge + minOf(checking, Long.MAX_VALUE - searchCharge)
            armWork[arm] += charge
            chargedWork += minOf(charge, Long.MAX_VALUE - chargedWork)
            diagnostics?.onEvent?.invoke(PortfolioEvent.Charged(claim.segment, arm, work, checking, charge, failed))
            val observer = if (workers[arm].auxiliaryProof) checkNotNull(proofProgress) else progress
            if (newSearch) observer.startSearch(arm)
            if (stats != null) {
                if (cumulative) {
                    liveStats[arm] = stats
                } else {
                    completedStats[arm] = (completedStats[arm] ?: SolveStats.EMPTY).mergedWith(stats)
                }
                observer.observe(account, arm, stats)
                if (!numericalContinuationQueued && lanes == 1 && diagnostics == null &&
                    workers[arm].label == "bt/lp-default" && !failed && claim.fault == null
                ) {
                    val advice = stats.lp.phases["DIRECTIONAL_BRANCH_NODE"]?.outcomes.orEmpty()
                    if (advice.getOrElse("NUMERICAL_CHECKED_HISTORY_VARIABLE_COMMIT_CHANGED") { 0L } > 0L ||
                        advice.getOrElse("NUMERICAL_CHECKED_HISTORY_VARIABLE_COMMIT_WITHHELD") { 0L } > 0L
                    ) {
                        numericalContinuationQueued = true
                        numericalContinuationArm = arm
                        // Give peers a chance to consume the slice's shared evidence.
                        numericalContinuationEligibleAt = claim.segment + 2
                    }
                }
            }
            contributions?.drain { kind, origin, amount ->
                if (origin in workers.indices) ledgerFor(origin).credit(origin, kind.signal, amount)
            }
            if (!failed) recordDecisionContinuation(claim, work)
            val paidWork = if (diagnostics == null) work else charge
            val credit = account.pendingCreditOf(arm)
            val earned = account.settle(arm, paidWork)
            val settled = PortfolioProgress(arm,
                if (claim.closedProof) PortfolioPhase.PROOF_CLOSURE else claim.selectedPhase,
                work, claim.armElapsed().inWholeNanoseconds, claim.verificationWork,
                claim.improved, failed, credit, earned,
                acceptedIncumbents = claim.acceptedIncumbents, refuted = claim.fault != null,
                checkingNanos = claim.checkingNanos, initializationNanos = claim.initializationNanos,
                initializationWork = claim.initializationWork,
                constructionNanos = if (!recorded[arm]) workers[arm].constructionNanos else 0,
                preparing = claim.preparing)
            recorded[arm] = true
            progressLog.record(settled, claim.checkingNanos)
            onProgress?.invoke(PortfolioEvent.Progressed(settled))
            val reward = if (failed || claim.fault != null) {
                (scopedReward as? SourceRateReward)?.reward(settled)
                0.0
            } else rewardFor(settled)
            if ((!failed && claim.fault == null && earned > 0.0) || claim.improved) productive[arm] = true
            val unproductiveTrial = claim.hadIncumbent && arm in incumbentProbeArms && !productive[arm] &&
                !failed && claim.fault == null
            if (unproductiveTrial) {
                trialStarted[arm] = true
                if (claim.preparing) {
                    trialPreparationTime[arm] += claim.trialTime
                    trialPreparationWork[arm] += minOf(charge, trialWorkLimit - trialPreparationWork[arm])
                }
                if (!claim.preparing) {
                    trialSearchTime[arm] += claim.trialTime
                    val trialWork = if (diagnostics == null) work else charge
                    if (trialWork > 0L) trialSearchWork[arm] += minOf(trialWork, trialWorkLimit - trialSearchWork[arm])
                }
            }
            if (!unproductiveTrial && !workers[arm].auxiliaryProof) {
                val weight = (if (failed) maxOf(paidWork, claim.sliceWork) else paidWork).toDouble() / claim.sliceWork
                bandit.update(arm, reward, weight)
                diagnostics?.onEvent?.invoke(PortfolioEvent.Rewarded(arm, reward, weight))
                val family = policyFamily(arm)
                val observableSearch = family.observable && work > 0L && !claim.preparing &&
                    failure !is SearchInitializationCancelled
                val familyReward = (scopedReward as? SourceRateReward)?.familyReward
                val familyWeight = if (familyReward == null) 1.0 else
                    (settled.nanos.coerceAtLeast(0L).toDouble() + settled.constructionNanos.coerceAtLeast(0L)) /
                        (baseSliceMillis.toDouble() * 1_000_000.0)
                families.record(family, progressed = reward > 0.0, plateau = improving || observableSearch,
                    reward = familyReward, weight = familyWeight)
            }
            // Credit an arm earns while others run, from peers using what it shared, pays out now as one segment's
            // evidence: an arm the policy has stopped picking would otherwise hold it forever.
            for (other in workers.indices) {
                val idleAccount = ledgerFor(other)
                if (other == arm || busy[other] || retired[other] || !idleAccount.hasPending(other)) continue
                val idleCredit = idleAccount.pendingCreditOf(other)
                val idleProgress = PortfolioProgress(other,
                    if (feasibilityComplete) PortfolioPhase.IMPROVEMENT else PortfolioPhase.FEASIBILITY,
                    0, 0, 0, false, false, idleCredit, idleAccount.settleIdle(other, claim.sliceWork),
                    idleCredit = true)
                progressLog.record(idleProgress, 0)
                onProgress?.invoke(PortfolioEvent.Progressed(idleProgress))
                val idleReward = rewardFor(idleProgress)
                if (idleProgress.ordinaryReward > 0.0) productive[other] = true
                if (!workers[other].auxiliaryProof) {
                    bandit.update(other, idleReward, 1.0)
                    diagnostics?.onEvent?.invoke(PortfolioEvent.Rewarded(other, idleReward, 1.0))
                }
            }
            log.record(arm, work, claim.armElapsed().inWholeMilliseconds, reward, failed)
            if (failed && failure != null && failure !is UnsoundnessException) log.failure(arm, failure, phase)
            // The probe runs at the base slice for every arm, so its cost stays flat in the arm count.
            if (!claim.probing && !claim.preparationRevisit && !unproductiveTrial &&
                !workers[arm].auxiliaryProof
            ) {
                slice = grow(slice, maxSliceMillis)
                sliceWork = grow(sliceWork, maxSliceWork)
            }
            val trialExit = when {
                !unproductiveTrial -> null
                trialSearchWork[arm] >= trialWorkLimit -> "trial-search-work"
                diagnostics != null && trialPreparationWork[arm] >= trialWorkLimit -> "trial-preparation-work"
                diagnostics == null && trialSearchTime[arm] >= trialTimeLimit -> "trial-search-time"
                diagnostics == null && trialPreparationTime[arm] >= preparationTimeLimit -> "trial-preparation-time"
                else -> null
            }
            if (trialExit != null) retire(arm, trialExit)
        }

        // Call under locked.
        fun quarantine(claim: Claim) {
            val worker = workers[claim.arm]
            log.fault(claim.arm)
            retire(claim.arm, "source-fault")
            onFault?.invoke(ArmFault(worker.label, worker.armId, checkNotNull(claim.fault)))
        }

        // Call under locked.
        fun retire(arm: Int, cause: String) {
            if (retired[arm]) return
            retired[arm] = true
            if (decisionContinuation?.arm == arm) decisionContinuation = null
            lifecycle(arm, PortfolioLifecycleKind.RETIRED)
            emitExit(arm, cause)
            diagnostics?.onEvent?.invoke(PortfolioEvent.Retired(arm))
            remaining--
            closeHandle(arm)
            if (remaining == 0) finish()
        }

        private fun emitExit(arm: Int, cause: String) {
            val observations = exits ?: return
            val observer = onProgress ?: return
            observer(observations.event(arm, workers[arm].label, cause))
        }

        fun folded(): SolveStats {
            val stats = (completedStats.filterNotNull() + liveStats.filterNotNull())
                .fold(SolveStats.EMPTY) { acc, snapshot -> acc.mergedWith(snapshot) }
            val lp = if (!numericalContinuationQueued) stats.lp else stats.lp.copy(
                phases = stats.lp.phases + ("BRANCH_CONTINUATION_NODE" to LpPhaseStats(outcomes = mapOf(
                    "QUEUED" to 1L, "OFFERED" to if (numericalContinuationOffered) 1L else 0L,
                    "SATISFIED_ORDINARILY" to if (numericalContinuationSatisfiedOrdinarily) 1L else 0L,
                ))),
            )
            return stats.copy(
                lp = lp,
                run = stats.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds),
                portfolio = log.stats(ledger, proofLedger ?: ledger).copy(
                    profile = profile, reseedStaleThreshold = reseedStaleThreshold,
                    baseSliceWork = baseSliceWork, maxSliceWork = maxSliceWork, sliceGrowth = sliceGrowth,
                    invocationNanos = epoch.elapsedNow().inWholeNanoseconds,
                    heuristicStarts = if (initialHeuristics.isEmpty()) emptyList() else listOf(
                        HeuristicStartStats(baseSliceWork,
                            initialHeuristics.associate { workers[it].label to heuristicSampleWork[it] },
                            heuristicSampled, heuristicSampleCompletion),
                    ),
                ),
            )
        }

        fun closeHandle(arm: Int) {
            val handle = handles[arm] ?: return
            val closingStarted = runTimeSource.markNow()
            val closed = runCatching { handle.close() }
            progressLog.disposed(arm, closingStarted.elapsedNow().inWholeNanoseconds)
            val final = runCatching {
                when (handle) {
                    is ResumableSearch -> handle.stats
                    is ResumableSolve -> handle.stats
                    else -> null
                }
            }
            // Closing can finalize counters; each handle contributes its last snapshot exactly once.
            val stats = final.getOrNull() ?: liveStats[arm]
            if (stats != null) completedStats[arm] = (completedStats[arm] ?: SolveStats.EMPTY).mergedWith(stats)
            liveStats[arm] = null
            handles[arm] = null
            val failure = closed.exceptionOrNull()
            if (failure != null) {
                final.exceptionOrNull()?.let(failure::addSuppressed)
                throw failure
            }
            final.getOrThrow()
        }

        private fun closeAll(primaryFailure: Throwable?) {
            var closeFailure: Throwable? = null
            for (i in handles.indices) {
                try {
                    try {
                        if (!retired[i]) {
                            lifecycle(i, PortfolioLifecycleKind.RETIRED)
                            emitExit(i, if (primaryFailure == null) "invocation-close" else "invocation-failure")
                        }
                    } finally {
                        closeHandle(i)
                    }
                } catch (failure: Throwable) {
                    closeFailure?.addSuppressed(failure) ?: run { closeFailure = failure }
                }
                handles[i] = null
            }
            closeFailure?.let { failure -> primaryFailure?.addSuppressed(failure) ?: throw failure }
        }

        private fun rewardFor(progress: PortfolioProgress): Double =
            (scopedReward?.reward(progress) ?: progress.ordinaryReward).also {
                require(it.isFinite() && it in 0.0..1.0) { "portfolio reward must be finite and in [0, 1]" }
            }
    }

    private fun retirementCause(failure: Throwable?): String = when (failure) {
        null -> "terminal"
        is SearchInitializationCancelled -> "initialization-cancelled"
        else -> "failure"
    }

    private fun instructionsFor(work: Long): Long = (work * lsInstructionsPerWork).toLong().coerceAtLeast(1L)

    // A whole segment runs until the run ends, so it has no allowance of its own.
    private fun instructionsOf(claim: Claim): Long =
        if (claim.whole) Long.MAX_VALUE else instructionsFor(claim.sliceWork)

    private fun countedWork(claim: Claim, stats: SolveStats?): Long {
        val worker = workers[claim.arm]
        val instructions = stats?.ls?.moves?.sum ?: 0.0
        return when {
            claim.whole -> countedInstructions(claim, instructions)

            worker.acceptsInstructionBudget && worker.family == ArmFamily.LocalSearch ->
                countedInstructions(claim, instructions)

            // ALNS charges its outer repair allowances independently of the inner solver's move count.
            else -> claim.sliceWork
        }
    }

    private fun countedInstructions(claim: Claim, instructions: Double, auxiliaryWork: Long = 0L): Long {
        val spent = (instructions / lsInstructionsPerWork).toLong()
        val native = when {
            claim.whole -> spent
            instructions >= instructionsOf(claim) -> claim.sliceWork
            else -> minOf(spent, claim.sliceWork)
        }
        claim.includesWorkRepayment = auxiliaryWork < 0L
        return native + auxiliaryWork.coerceIn(-native, Long.MAX_VALUE - native)
    }

    // The time slice, or probeSliceMillis for a counted arm's probe, capped at remainingShare of the time the run has
    // left so the probes and a few grown slices cannot spend a short budget before the policy gets to choose.
    private fun segmentToken(worker: PortfolioWorker, cancellation: ExecutionControl, claim: Claim): ExecutionControl {
        if (diagnostics != null) return cancellation
        if (claim.whole) return cancellation
        val slice = if (claim.probing && worker.acceptsInstructionBudget) probeSliceMillis else claim.sliceMillis
        return until(slice) or cancellation.shorten(remainingShare(claim))
    }

    // The offered segment deadline also bounds search after atomic handle construction.
    private fun remainingMillis(token: ExecutionControl): Long = token.deadline()?.let {
        (-it.elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L)
    } ?: Long.MAX_VALUE

    // Half the remaining time split between families, not arms: the policy shares time by family, and a share per
    // arm would chop a proof into pieces too short to finish. Each probe takes its probe-weighted share, so the
    // probes together never take more than half the run.
    private fun remainingShare(claim: Claim): Double =
        if (claim.probing) REMAINING_SHARE * claim.probeFraction else REMAINING_SHARE / familyCount

    private fun until(millis: Long): ExecutionControl =
        ExecutionControl.until(runTimeSource.markNow() + millis.milliseconds)

    private fun grow(current: Long, cap: Long): Long = (current * sliceGrowth).toLong().coerceAtMost(cap)

    override fun close() {
        workers.forEach { runCatching { it.close() } }
    }

    /** The default policy factory and its constants. */
    companion object {
        /** Full segments after which an observation counts half as much; see [thompson]. */
        const val DEFAULT_HALF_LIFE: Double = 200.0

        /** Default share of the bandit's evidence kept across the first incumbent. */
        const val DEFAULT_PHASE_RETENTION: Double = 0.25

        /**
         * Discounted Thompson sampling, the default policy, on [lanes] threads. Evidence fades over [halfLife] full
         * segments so the schedule follows whichever arm is paying now.
         */
        fun thompson(
            workers: List<PortfolioWorker>,
            lanes: Int = 1,
            seed: Long = 0L,
            halfLife: Double = DEFAULT_HALF_LIFE,
            baseSliceMillis: Long = 2_000,
            maxSliceMillis: Long = 60_000,
            sliceGrowth: Double = 1.5,
            reseedStaleThreshold: Int = 3,
            baseSliceWork: Long = 5_000,
            probeSliceMillis: Long = 1_000,
            phaseRetention: Double = DEFAULT_PHASE_RETENTION,
            profile: ProblemProfile? = null,
            witnessCheck: WitnessCheck? = null,
            onFault: ((ArmFault) -> Unit)? = null,
            minShares: DoubleArray = DoubleArray(0),
            maxSliceWork: Long = 150_000,
            diagnostics: PortfolioDiagnostics? = null,
            rewardPolicy: PortfolioRewardPolicy? = null,
            onProgress: ((PortfolioEvent) -> Unit)? = null,
        ): Portfolio = Portfolio(
            workers = workers,
            bandit = DiscountedThompson(workers.size, Random(diagnostics?.seed ?: seed), halfLife),
            lanes = lanes,
            baseSliceMillis = baseSliceMillis,
            maxSliceMillis = maxSliceMillis,
            sliceGrowth = sliceGrowth,
            reseedStaleThreshold = reseedStaleThreshold,
            baseSliceWork = baseSliceWork,
            maxSliceWork = maxSliceWork,
            probeSliceMillis = probeSliceMillis,
            phaseRetention = phaseRetention,
            profile = profile,
            witnessCheck = witnessCheck,
            onFault = onFault,
            minShares = minShares,
            diagnostics = diagnostics,
            rewardPolicy = rewardPolicy,
            onProgress = onProgress,
        )
    }
}

// The share of the time a run has left that its arms' next segments may take together; see `Portfolio.segmentToken`.
private const val REMAINING_SHARE = 0.5

private const val AUXILIARY_SEARCH_WORK_ALLOWANCES = 12
private const val AUXILIARY_SEARCH_TIME_ALLOWANCES = 4
private const val AUXILIARY_PREPARATION_ALLOWANCES = 12

// Most of an arm's time incumbent checks may take; see `Portfolio.minimize`.
private const val CHECK_SHARE = 0.2

private fun ExecutionControl.alsoStoppedBy(flag: AtomicBoolean): ExecutionControl =
    withStopFlag( flag)
