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
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.result.BooleanProofStats
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.UnsoundnessException
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withStopFlag
import com.eignex.klause.util.workScheduled
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.parallelRun
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.random.Random
import kotlin.time.ComparableTimeMark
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
    // Arm-selection policy over rewards in `[0, 1]`; see `thompson` for the default.
    private val bandit: UnivariateBandit,
    /** Threads running segments at once; capped at the number of arms, since an arm runs on one lane at a time. */
    lanes: Int = 1,
    // First time slice of a non-resumable arm: the only bound on one with no work counter, an outer one on a
    // counted arm.
    private val baseSliceMillis: Long = 2_000,
    // Cap on a single segment's time slice.
    private val maxSliceMillis: Long = 60_000,
    // Geometric growth applied to a restarting arm's slice after each segment.
    private val sliceGrowth: Double = 1.5,
    // Work the first segment of a counted arm spends; later segments grow by `sliceGrowth` up to `maxSliceWork`.
    //
    // Work is measured in node-equivalents for every engine: a backtrack arm spends one per search node plus its LP
    // work, a local-search or ALNS arm one per `lsInstructionsPerWork` instructions. A common unit gives every arm a
    // comparable turn.
    //
    // A counted segment ends at its work or its time slice, whichever comes first. A work-bound segment pauses at
    // the same point for the same incoming state, where a time-bound one pauses somewhere different on every run.
    // The time slice covers models where `lsInstructionsPerWork` misprices an arm's steps.
    private val baseSliceWork: Long = 5_000,
    // Cap on a single counted segment's work.
    private val maxSliceWork: Long = 150_000,
    // Wall-clock cap on a counted arm's probe segment, which every arm runs before the policy has seen any.
    private val probeSliceMillis: Long = 1_000,
    // Local-search instructions that cost as much as one search node.
    private val lsInstructionsPerWork: Double = LS_INSTRUCTIONS_PER_WORK,
    // Non-improving segments before an observable arm reseeds; scheduled restarting backtrack arms count
    // equivalent base work segments. Whole lanes count each positive-work return. `0` disables re-seeding.
    private val reseedStaleThreshold: Int = 3,
    // Share of the bandit's evidence that survives the first incumbent. Finding a solution and improving one are
    // different jobs, so the improvement phase starts with a weak memory of the feasibility phase. Applies to
    // `thompson`'s policy and to priced family evidence; another policy keeps its evidence.
    private val phaseRetention: Double = DEFAULT_PHASE_RETENTION,
    // The model's classification, which sets the lean each engine family starts from; null leans none.
    private val profile: ProblemProfile? = null,
    // Checks every result an arm claims before it is accepted; null trusts the arms.
    private val witnessCheck: WitnessCheck? = null,
    // Told about each arm the run quarantines for a refuted claim.
    private val onFault: ((ArmFault) -> Unit)? = null,
    // Minimum share per arm, measured in segment time or solve-wide node charges in bounded serial satisfaction.
    // Empty owes none. An arm below its share is scheduled before the policy chooses.
    private val minShares: DoubleArray = DoubleArray(0),
    // Optional charged-work schedule and streaming diagnostics for reproducible experiments.
    private val diagnostics: PortfolioDiagnostics? = null,
    // Physical progress stream; it grants no deterministic scheduling or proof authority.
    private val onProgress: ((PortfolioEvent) -> Unit)? = null,
) : PortfolioExecutor {
    internal var runTimeSource: TimeSource.WithComparableMarks = TimeSource.Monotonic
    internal var reproducible: Boolean = false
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
    internal var improvementProofShare: Double = 0.5
        set(value) {
            require(value.isFinite() && value in 0.5..1.0)
            field = value
        }

    // The caller's score every arm minimizes, or null for a linear objective.
    private val scorer = workers.firstNotNullOfOrNull { it.scorer }

    internal var evidenceVerification: PortfolioEvidence? = workers.firstNotNullOfOrNull { it.evidenceModel }?.let {
        val verifier = PortfolioEvidence(it, scorer?.let(::scoreVerifier) ?: CandidateVerifier.trusting())
        val binding = workers.firstNotNullOfOrNull { worker -> worker.sharingInvocation }
        if (binding != null && workers.all { worker -> worker.sharingInvocation?.matches(binding) == true }) {
            verifier.bindInvocation(binding)
        }
        verifier
    }

    private val lanes = minOf(lanes, workers.size)

    // The policy shares the run's time between families, not arms; see `remainingShare`.
    private val familyCount = workers.distinctBy { it.family }.size

    init {
        require(workers.isNotEmpty()) { "Portfolio must have at least one worker" }
        require(workers.all { it.scorer === scorer }) {
            "workers of one portfolio must minimize one objective; PortfolioBuilder builds workers that share a score"
        }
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
    override fun solve(cancellation: ExecutionControl): SolveResult =
        openSolve(cancellation).use { handle ->
            handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) ?: handle.finish()
        }

    internal fun openSolve(cancellation: ExecutionControl): PortfolioSolveHandle {
        val run = Schedule(cancellation, arrayOfNulls<ResumableSolve>(workers.size), reserveByNodeBudget = true)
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

        @Suppress("TooGenericExceptionCaught")
        fun segment(claim: PortfolioClaim) {
            val arm = claim.arm
            val worker = workers[arm]
            val opening = run.handles[arm] == null
            val armToken = segmentToken(worker, run.token, claim, run.activeTurn)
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
                val turn = run.activeTurn
                val solveNodes = when {
                    turn == null -> claim.handleNodes
                    claim.handleNodes < 0L -> turn.decisionsLeft(nodeBudget)
                    else -> minOf(claim.handleNodes, turn.decisionsLeft(nodeBudget))
                }
                val outcome = runCatching {
                    val millis = remainingMillis(armToken)
                    if (worker.acceptsInstructionBudget && handle is InstructionSlicedSolve) {
                        handle.runScheduledSlice(
                            run.token, millis, instructionsOf(claim), claim.handleNodes, lsInstructionsPerWork,
                        )
                    } else {
                        handle.runSlice(run.token, millis, solveNodes)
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
                        openingFailure != null -> FailurePhase.Opening
                        handle != null -> FailurePhase.Slice
                        else -> FailurePhase.OneShot
                    },
                    turnInterrupted = r == null &&
                        run.activeTurn?.let { claim.turnCapped || it.paused(nodeBudget) } == true,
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

        return object : PortfolioSolveHandle {
            private var terminal: SolveResult? = null
            private var finalStats: SolveStats? = null
            private var closed = false

            override val isDone: Boolean get() = terminal != null
            override val stats: SolveStats get() = finalStats ?: foldSolveStats(run, proofTasks)
            override val work: Long get() = run.locked { run.scheduler.chargedWork }

            @Suppress("TooGenericExceptionCaught")
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                terminal?.let { return it }
                check(!closed) { "portfolio solve session is closed" }
                if (sliceNodes == 0L) return null
                val active = activeTurnFor(sliceMillis, sliceNodes, Cancellation.Never, run.workScheduled)
                var failure: Throwable? = null
                try {
                    run.runTurn(global, active, ::segment)
                } catch (caught: Throwable) {
                    failure = caught
                }
                if (failure != null) {
                    closeResources(failure)
                    throw failure
                }
                return if (run.isFinished || run.token() || global() || run.workLimitReached) finish() else null
            }

            override fun finish(): SolveResult {
                terminal?.let { return it }
                closeResources(null)
                val folded = stats
                val result = when (val r = decided) {
                    is SolveResult.Sat -> r.copy(stats = folded)

                    is SolveResult.Unsat -> r.copy(stats = folded)

                    else -> if (run.allRetired) {
                        SolveResult.Unknown(PortfolioReduction.unsettledReason(
                            verdicts.filterIsInstance<SolveResult.Unknown>().map { it.reason },
                        ), folded)
                    } else {
                        SolveResult.Unknown(when {
                            cancellation.deadline()?.hasPassedNow() == true ||
                                run.token.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
                            run.workLimitReached || nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
                            else -> TerminationReason.Cancelled
                        }, folded)
                    }
                }
                return qualify(result).also { terminal = it }
            }

            override fun close() = closeResources(null)

            @Suppress("TooGenericExceptionCaught")
            private fun closeResources(primaryFailure: Throwable?) {
                if (closed) return
                closed = true
                var failure = primaryFailure
                try {
                    run.close(failure)
                } catch (caught: Throwable) {
                    if (failure == null) failure = caught else failure.suppressPortfolioFailure(caught)
                }
                try {
                    proofTasks?.close()
                } catch (caught: Throwable) {
                    if (failure == null) failure = caught else failure.suppressPortfolioFailure(caught)
                }
                lastBooleanProofTasks = proofTasks?.size ?: 0
                lastBooleanProofCompleted = proofTasks?.completed ?: 0
                lastBooleanProofWork = proofTasks?.work ?: 0L
                lastBooleanProofProbeWork = proofTasks?.probeWork ?: 0L
                lastBooleanProofProbeSegments = proofTasks?.probeSegments ?: 0
                lastBooleanProofRetainedProbes = proofTasks?.retainedProbes ?: 0
                lastBooleanProofPartitionLiteral = proofTasks?.partitionLiteral
                finalStats = foldSolveStats(run, proofTasks)
                if (primaryFailure == null && failure != null) throw failure
            }
        }
    }

    private fun foldSolveStats(run: Schedule<ResumableSolve>, proofTasks: BooleanProofPortfolio?): SolveStats =
        run.folded().let { folded ->
            val reportAttempt = disjointBooleanProof && (!automaticBooleanProof || proofTasks != null)
            if (!reportAttempt) folded else folded.copy(portfolio = folded.portfolio.copy(
                booleanProof = folded.portfolio.booleanProof + BooleanProofStats(
                    lastBooleanProofTasks, lastBooleanProofCompleted, lastBooleanProofProbeSegments,
                    lastBooleanProofProbeWork, lastBooleanProofWork, lastBooleanProofDecline,
                    lastBooleanProofRetainedProbes,
                ),
            ))
        }

    private fun activeTurnFor(
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        workScheduled: Boolean,
    ): ActiveTurn? {
        val bounded = sliceNodes >= 0L || sliceMillis != Long.MAX_VALUE || pause !== Cancellation.Never
        if (!bounded) return null
        val decisionAllowance = if (sliceNodes >= 0L && nodeBudget != null) sliceNodes else Long.MAX_VALUE
        val workAllowance = when {
            sliceNodes < 0L -> Long.MAX_VALUE
            nodeBudget != null -> maxOf(sliceNodes, MIN_TURN_WORK)
            else -> sliceNodes
        }
        val deadline = if (!workScheduled && sliceMillis != Long.MAX_VALUE) {
            runTimeSource.markNow() + sliceMillis.milliseconds
        } else null
        return ActiveTurn(decisionAllowance, workAllowance, nodeBudget?.spent ?: 0L, deadline, pause)
    }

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
     * retains any incumbent as [MinimizeResult.BestFound]. A caller's objective that admits none of the feasible points
     * ends the run [MinimizeResult.Unknown] with [TerminationReason.SolutionsRejected], and an exception it throws
     * propagates. `onImprovement` fires for strict global improvements,
     * tagged with the producing arm in incumbent installation order.
     */
    override fun minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
    ): MinimizeResult = openMinimize(cancellation, onImprovement).use(::runToEnd)

    internal fun <V> minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck? = null,
        onAccepted: ((AcceptedPortfolioIncumbent<V>) -> Unit)? = null,
    ): MinimizeResult =
        openMinimize(cancellation, onImprovement, incumbents, terminalCheck, onAccepted).use(::runToEnd)

    private fun runToEnd(handle: PortfolioMinimizeHandle): MinimizeResult =
        handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} ?: handle.finish()

    internal fun openMinimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)? = null,
    ): PortfolioMinimizeHandle {
        val linear = exactLinearObjective
        val scored = scorer?.takeIf { it.exact }
        return when {
            linear != null -> openMinimize(cancellation, onImprovement, PortfolioIncumbents.exact(linear))
            scored != null -> openMinimize(cancellation, onImprovement, PortfolioIncumbents.scored(scored))
            else -> openMinimize(cancellation, onImprovement, PortfolioIncumbents.floating())
        }
    }

    @Suppress("TooGenericExceptionCaught")
    internal fun <V> openMinimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck? = null,
        onAccepted: ((AcceptedPortfolioIncumbent<V>) -> Unit)? = null,
    ): PortfolioMinimizeHandle {
        val run = Schedule(cancellation, arrayOfNulls<ResumableSearch>(workers.size))
        scorer?.takeFailure() // one an earlier run already threw
        val incumbent = incumbents.exchange
        if (incumbent.current() != null) run.locked {
            run.scheduler.endFeasibilityCoverage()
            run.scheduler.incumbentImproved()
            run.scheduler.startImprovementPhase()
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
        var solutionsRejected = false
        var exhaustionBound = Double.NEGATIVE_INFINITY
        var gapFloor = Double.POSITIVE_INFINITY
        val stopReasons = ArrayList<TerminationReason>()
        var terminalPublished = false
        var acceptedVersion = 0L
        var sliceIncumbent: ((MinimizeResult.WithSample) -> Unit)? = null

        // Install a strictly-improving incumbent and credit it to `claim`'s arm. Called under the run's lock, so the
        // check, the callback and the install are one step: concurrent lanes report improvements in the order they
        // installed and never report one a peer already beat.
        fun install(claim: PortfolioClaim, candidate: Candidate<MinimizeResult.WithSample, V>) {
            val r = qualify(candidate.assignment)
            val before = incumbent.current()
            if (!incumbents.isImproving(candidate.objective)) return
            val worker = workers[claim.arm]
            if (incumbent.offer(r.sample, candidate.objective) !is Publication.Installed) return
            claim.acceptedIncumbents++
            run.scheduler.endFeasibilityCoverage()
            val cutoffChanged = if (finiteCutoffConsumers && before != null) {
                val previousCutoff = incumbents.bound(before)
                val installedCutoff = incumbents.bound()
                !previousCutoff.isFinite() || !installedCutoff.isFinite() ||
                    previousCutoff.toBits() != installedCutoff.toBits()
            } else true
            run.scheduler.incumbentImproved(cutoffChanged)
            run.incumbentAvailable(incumbent.current()?.version ?: 0)
            try {
                acceptedVersion++
                onAccepted?.invoke(AcceptedPortfolioIncumbent(acceptedVersion, r.sample, candidate.objective))
                onImprovement?.invoke(AttributedImprovement(worker.label, worker.armId, start.elapsedNow(), r))
                sliceIncumbent?.invoke(r)
            } catch (failure: Throwable) {
                callbackFailure = failure
                run.finish()
                throw failure
            }
            claim.improved = true
            if (before != null) {
                run.scheduler.recordAcceptedImprovement(claim)
                if (claim.hadIncumbent) {
                    val reward = incumbents.gain(before.objective, candidate.objective)
                    run.scheduler.credit(claim.arm, Signal.Improvement, reward)
                }
            } else if (!claim.foundFirst) {
                claim.foundFirst = true
                run.scheduler.credit(claim.arm, Signal.FirstSolution, 1.0)
            }
        }

        // Check `claim`'s waiting candidate: refuted, it marks the arm faulty; verified, it goes to `install`. Checked
        // outside the lock: re-deriving a whole assignment is the costly part, and peers need not wait.
        fun check(claim: PortfolioClaim) {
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

        // Offer `claim`'s arm's candidate. Re-deriving a whole assignment can cost far more than the search took to
        // find it, and on a model whose incumbents come a millisecond apart a check on each one leaves the arm
        // verifying instead of searching. So the best candidate waits, and is checked once checks have taken no more
        // than `CHECK_SHARE` of the arm's time; whatever still waits is checked as the segment ends.
        fun accept(claim: PortfolioClaim, r: MinimizeResult.WithSample) {
            if (claim.fault != null) return
            val value = incumbents.valueOf(r) ?: return
            if (!incumbents.isImproving(value)) return
            val waiting = pending[claim.arm]
            if (waiting == null || incumbents.improves(value, waiting.objective)) {
                pending[claim.arm] = Candidate(r.reporting(incumbents.reportedExact(value)), value)
            }
            if (incumbent.current() == null || run.workScheduled || claim.checkDue()) check(claim)
        }

        fun segment(claim: PortfolioClaim) {
            val evaluationStarted = runTimeSource.markNow()
            val arm = claim.arm
            val worker = workers[arm]
            claim.hadIncumbent = incumbent.current() != null
            val opening = run.handles[arm] == null
            val armToken = segmentToken(worker, run.token, claim, run.activeTurn)

            // Every incumbent the arm reads, as a cutoff or as an assignment, records the cutoff it implies, so an arm
            // that read one never has its exhaustion promoted to optimality of its own incumbent.
            fun observe(current: VerifiedIncumbent<Sample, V>?): Double {
                val cutoff = incumbents.bound(current)
                run.exits?.cutoff(arm, cutoff, current?.version ?: 0L)
                observedCutoffs[arm] = cutoff.takeIf(Double::isFinite)
                if (current != null) run.incumbentRead(arm, current.version)
                return cutoff
            }
            val workerBound = { observe(incumbent.current()) }
            val workerIncumbents = IncumbentSource { incumbent.current().also(::observe) }
            val setup = runTimeSource.markNow()
            val opened = runCatching {
                // Native root setup is one operation. An expired probe must not discard a completed root.
                val openingToken = if (worker.atomicOptimizationOpening) run.token else armToken
                run.handles[arm] ?: worker.newResumableSearch(
                    workerBound, openingToken, incumbent.current()?.assignment, workerIncumbents,
                )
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
            val atomicHandle = handle != null && worker.atomicOptimizationOpening
            var openingConsumedSlice = false
            claim.preparing = handle?.preparationPending == true
            if (openingFailure == null && !atomicHandle) run.locked { run.firstQuery(arm) }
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
                    val millis = remainingMillis(armToken)
                    if (opening && atomicHandle && millis == 0L) {
                        openingConsumedSlice = true
                        claim.preparing = true
                        null
                    } else {
                        if (atomicHandle) run.locked { run.firstQuery(arm) }
                        offeredMillis = millis
                        val turn = run.activeTurn
                        val pausable = handle as? SlicePausableSearch
                        val pause = pausable?.let {
                            val reserve = claim.decisionPause(nodeBudget)
                            if (turn == null) reserve else Cancellation {
                                reserve?.isCancelled() == true || turn.paused(nodeBudget)
                            }
                        }
                        val nonPausableNodes = when {
                            turn == null -> claim.handleNodes
                            claim.handleNodes < 0L -> turn.decisionsLeft(nodeBudget)
                            else -> minOf(claim.handleNodes, turn.decisionsLeft(nodeBudget))
                        }
                        when {
                            pause != null -> pausable.runSliceWithPause(run.token, millis, claim.handleNodes, pause) {
                                accept(claim, it)
                            }
                            worker.acceptsInstructionBudget && handle is InstructionSlicedSearch -> {
                                handle.runScheduledSlice(
                                    run.token, millis, instructionsOf(claim), claim.handleNodes, lsInstructionsPerWork,
                                ) { accept(claim, it) }
                            }
                            else -> handle.runSlice(run.token, millis, nonPausableNodes) { accept(claim, it) }
                        }
                    }
                }
                claim.repaidWork = (handle as? SliceWorkAccounting)?.repaidWork ?: 0L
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
            scorer?.takeFailure()?.let { thrown ->
                callbackFailure = thrown
                run.finish()
            }
            callbackFailure?.let { throw it }
            val failed = failure != null && failure !is SearchInitializationCancelled
            if (failure is UnsoundnessException) claim.fault = failure.message
            (terminal as? MinimizeResult.WithSample)?.let { accept(claim, it) }
            check(claim)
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
                        val exact = completed.exactObjective
                        val gapBound = if (exact != null) PortfolioReduction.exactGapBound(exact, runGapFloor)
                        else PortfolioReduction.gapBound(optimalityGap, completed.objective,
                            completed.objective, armBound ?: Double.NEGATIVE_INFINITY)
                        MinimizeResult.Optimal(completed.sample, completed.objective, completed.stats,
                            evidence = completed.evidence, semantics = completed.semantics,
                            gapBound = gapBound, exactObjective = exact)
                    } else completed
                    else -> completed
                }
            }
            // The arm saw every feasible point and the objective refused each, so no peer has one to find.
            val rejectsAll = unrestrictedExhaustion &&
                (terminal as? MinimizeResult.Unknown)?.reason == TerminationReason.SolutionsRejected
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
            claim.trialTime = evaluationStarted.elapsedNow()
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
                        openingFailure != null -> FailurePhase.Opening
                        handle != null -> FailurePhase.Slice
                        else -> FailurePhase.OneShot
                    },
                    turnInterrupted = terminal == null &&
                        run.activeTurn?.let { claim.turnCapped || it.paused(nodeBudget) } == true,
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
                if (claim.foundFirst) run.scheduler.startImprovementPhase()
                if (handle != null && terminal == null && !failed) {
                    run.scheduler.paused(claim, openingConsumedSlice, noMoves = stats?.ls?.moves?.sum == 0.0)
                }
                if (handle != null && (worker.family.observable || worker.restartingSearch) &&
                    terminal == null && !failed &&
                    incumbent.current() != null && run.scheduler.reseedAllowed(arm)
                ) {
                    if (claim.improved) {
                        staleCredits[arm] = 0.0
                    } else if (work > 0L && (handle as? ReseedGuard)?.canReseed != false &&
                        reseedStaleThreshold > 0
                    ) {
                        staleCredits[arm] += if (!claim.whole &&
                            (worker.family == ArmFamily.Backtrack || claim.turnCapped)
                        ) {
                            minOf(work.toDouble() / baseSliceWork, 1.0)
                        } else 1.0
                        if (staleCredits[arm] >= reseedStaleThreshold) {
                            val closed = runCatching { run.closeHandle(arm) }
                            closed.onFailure {
                                run.log.failure(arm, it, FailurePhase.Close)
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
                if (rejectsAll && incumbent.current() == null) {
                    solutionsRejected = true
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

        return object : PortfolioMinimizeHandle {
            private var terminal: MinimizeResult? = null
            private var finalStats: SolveStats? = null
            private var closed = false

            override val isDone: Boolean get() = terminal != null
            override val stats: SolveStats get() = finalStats ?: run.folded()
            override val work: Long get() = run.locked { run.scheduler.chargedWork }

            override fun runSliceWithPause(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                pause: Cancellation,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? {
                terminal?.let { return it }
                check(!closed) { "portfolio minimize session is closed" }
                if (pause.isCancelled() || sliceNodes == 0L) return null
                val active = activeTurnFor(sliceMillis, sliceNodes, pause, run.workScheduled)
                var failure: Throwable? = null
                sliceIncumbent = onIncumbent
                try {
                    run.runTurn(global, active, ::segment)
                } catch (caught: Throwable) {
                    failure = caught
                } finally {
                    sliceIncumbent = null
                }
                if (failure != null) {
                    closed = true
                    finalStats = run.folded()
                    throw failure
                }
                return if (run.isFinished || run.token() || global() || run.workLimitReached) finish() else null
            }

            override fun finish(): MinimizeResult {
                terminal?.let { return it }
                close()
                val folded = stats
                unbounded?.let { return qualify(it.copy(stats = folded)).also { res -> terminal = res } }
                // ExecutionControl or retirement stopped a still-open search: keep the incumbent or report Unknown.
                val current = incumbent.current()
                val standing = incumbents.projected(current)
                val exact = current?.let { incumbents.reportedExact(it.objective) }
                val stopped = when {
                    solutionsRejected -> TerminationReason.SolutionsRejected
                    run.allRetired -> PortfolioReduction.unsettledReason(stopReasons)
                    cancellation.deadline()?.hasPassedNow() == true ||
                        run.token.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
                    run.workLimitReached || nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
                    else -> TerminationReason.Cancelled
                }
                val reason = PortfolioReduction.standingReason(stopped, standing != null)
                val shared = sharedObjectiveBound?.current() ?: Double.NEGATIVE_INFINITY
                val proved = minOf(maxOf(exhaustionBound, shared), gapFloor)
                val gapBound = if (exact != null) PortfolioReduction.exactGapBound(exact, gapFloor) else standing?.let {
                    PortfolioReduction.gapBound(optimalityGap, it.objective, incumbents.bound(current), proved)
                }
                return qualify(PortfolioReduction.terminal(
                    standing, dirty = !exhausted, reason, folded, gapBound, exactObjective = exact,
                )).also { terminal = it }
            }

            override fun close() {
                if (closed) return
                closed = true
                try {
                    run.close()
                } finally {
                    finalStats = run.folded()
                }
            }
        }
    }

    private fun verifyWitness(worker: PortfolioWorker, sample: Sample, value: Double?): Verification<Sample, Double?> {
        evidenceVerification?.let { return it.witness(worker, sample, value) }
        val reason = witnessCheck?.refute(sample, value)
        return if (reason == null) Verification.Accepted(Candidate(sample, value)) else Verification.Rejected(reason)
    }

    private class ActiveTurn(
        val decisionAllowance: Long,
        val workAllowance: Long,
        val nodeStart: Long,
        val deadline: ComparableTimeMark?,
        val externalPause: Cancellation,
    ) {
        var workSpent = 0L

        fun decisionsLeft(budget: NodeBudget?): Long =
            if (decisionAllowance == Long.MAX_VALUE || budget == null) Long.MAX_VALUE
            else (decisionAllowance - (budget.spent - nodeStart)).coerceAtLeast(0L)

        fun workLeft(): Long =
            if (workAllowance == Long.MAX_VALUE) Long.MAX_VALUE
            else (workAllowance - workSpent).coerceAtLeast(0L)

        fun millisLeft(): Long =
            deadline?.let { (-it.elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L) } ?: Long.MAX_VALUE

        fun paused(budget: NodeBudget?): Boolean =
            externalPause.isCancelled() || decisionsLeft(budget) == 0L || workLeft() == 0L ||
                deadline?.hasPassedNow() == true

        fun cap(budget: NodeBudget?): TurnCap = TurnCap(workLeft(), decisionsLeft(budget), millisLeft())
    }

    // The state one `solve` or `minimize` call shares across its lanes. Everything but the handles is touched under
    // locked; a handle is advanced only by the lane holding its arm; preparation hints are read only while the arm
    // is idle.
    @Suppress("TooGenericExceptionCaught")
    private inner class Schedule<H : AutoCloseable>(
        cancellation: ExecutionControl,
        val handles: Array<H?>,
        reserveByNodeBudget: Boolean = false,
    ) {
        private var availability: ((Int) -> Boolean)? = null
        private val observedContinuations = if (onProgress == null) null else BooleanArray(workers.size)
        val exits = if (workerExitReporting) onProgress?.let { PortfolioExitObservations(workers.size) } else null

        @Suppress("LongParameterList")
        fun observeContinuation(
            claim: PortfolioClaim, handle: ResumableSearch?, retained: Boolean, work: Long, offeredMillis: Long?,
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

        val workScheduled: Boolean = diagnostics != null || reproducible || cancellation.workScheduled()
        private var sliceGlobal: ExecutionControl = ExecutionControl.Never
        private val external = object : ExecutionControl() {
            override val workScheduled: Boolean = this@Schedule.workScheduled
            override fun isCancelled(): Boolean = cancellation() || sliceGlobal()
            override fun deadline(): ComparableTimeMark? {
                if (this@Schedule.workScheduled) return null
                val a = cancellation.deadline()
                val b = sliceGlobal.deadline()
                return when {
                    a == null -> b
                    b == null -> a
                    a < b -> a
                    else -> b
                }
            }
            override val accounting get() = cancellation.accounting
            override val admission get() = admissionFrom(cancellation)
            override val stopPolling get() = cancellation.stopPolling
        }
        val token: ExecutionControl = external.alsoStoppedBy(stopped)
        val log = ScheduleLog(workers)
        private val progressLog = log.progress
        private val queried = BooleanArray(workers.size)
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
            if (handles[arm] is ResumableSearch && !snapshots[arm].hasResumableSearch) {
                snapshots[arm] = ArmSnapshot(hasResumableSearch = true)
            }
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
        private var remaining = workers.size
        private val snapshots = Array(workers.size) { ArmSnapshot() }
        val scheduler = PortfolioScheduler(
            SchedulingRoster(workers.map { it.schedulingArm() }, snapshots, busy, retired),
            SchedulerSettings(
                SliceLimits(baseSliceMillis, maxSliceMillis, baseSliceWork, maxSliceWork, sliceGrowth),
                runTimeSource, lanes, workScheduled, diagnostics, profile, phaseRetention, minShares,
                reserveBeforeIncumbentOnly = reserveBeforeIncumbentOnly,
                reserveByNodeBudget = reserveByNodeBudget,
                improvementProofShare = improvementProofShare,
                initialProbeWeights = initialProbeWeights,
                incumbentProbeArms = incumbentProbeArms,
                nodeBudget = nodeBudget,
            ),
            bandit,
        ) { progress ->
            progressLog.record(progress, progress.checkingNanos)
            onProgress?.invoke(PortfolioEvent.Progressed(progress))
        }

        val allRetired: Boolean get() = remaining == 0
        val workLimitReached: Boolean get() = locked { scheduler.workLimitReached }

        init {
            require(!workScheduled || lanes == 1) { "reproducible scheduling requires one lane" }
        }

        fun <T> locked(action: () -> T): T = lock.withLock { action() }

        private var startedRun = false
        private var closedRun = false
        var activeTurn: ActiveTurn? = null
            private set
        val isFinished: Boolean get() = stopped.load()

        // Every lane stops at its next poll and claims nothing more.
        fun finish() = stopped.store(true)

        private fun begin() {
            if (startedRun) return
            startedRun = true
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
        }

        // Rethrows the first failure a lane hit after closing every open handle, a close failure suppressed into it.
        fun runTurn(global: ExecutionControl, turn: ActiveTurn?, segment: (PortfolioClaim) -> Unit) {
            var failure: Throwable? = null
            try {
                begin()
                sliceGlobal = global
                activeTurn = turn
                parallelRun(List(lanes) { index -> { lane(index, segment) } })
            } catch (caught: Throwable) {
                failure = caught
            } finally {
                activeTurn = null
                sliceGlobal = ExecutionControl.Never
            }
            val firstLaneFailure = laneFailure.load()
            if (firstLaneFailure != null) {
                if (failure != null) firstLaneFailure.suppressPortfolioFailure(failure)
                failure = firstLaneFailure
            }
            if (failure != null) {
                close(failure)
                throw failure
            }
        }

        fun close(primaryFailure: Throwable? = null) {
            if (closedRun) return
            closedRun = true
            var failure = primaryFailure
            // The lanes have joined. Open handles hold the immutable indexes they still need.
            for (worker in workers) {
                worker.nativeProjection?.releaseNativeWatchSeed()
                worker.sharedPropagationIndexes?.release()
            }
            try {
                closeAll(failure)
            } catch (caught: Throwable) {
                val primary = failure
                if (primary == null) failure = caught else primary.suppressPortfolioFailure(caught)
            }
            for (i in workers.indices) {
                val worker = workers[i]
                worker.sharingMeter?.onImport = null
                worker.onLifecycle = null
            }
            if (startedRun) {
                try {
                    val finished = PortfolioEvent.Finished(when {
                        failure != null -> "failure"
                        stopped.load() && remaining > 0 -> "completed"
                        remaining == 0 -> "retired"
                        workLimitReached -> "work-limit"
                        else -> "external-stop"
                    }, locked { scheduler.chargedWork })
                    diagnostics?.onEvent?.invoke(finished)
                    onProgress?.invoke(finished)
                } catch (reporting: Throwable) {
                    val primary = failure
                    if (primary == null) failure = reporting else primary.suppressPortfolioFailure(reporting)
                }
            }
            if (primaryFailure == null && failure != null) throw failure
        }

        private val laneFailure = AtomicReference<Throwable?>(null)

        // The handler can run with an exhausted heap. Publishing the original requires no capturing lambda.
        private fun failLane(failure: Throwable) {
            laneFailure.compareAndSet(null, failure)
            finish()
        }

        private fun lane(index: Int, segment: (PortfolioClaim) -> Unit) {
            try {
                while (!token() && activeTurn?.paused(nodeBudget) != true) {
                    val claim = claim(index) ?: break
                    val started = runTimeSource.markNow()
                    var segmentFailure: Throwable? = null
                    try {
                        segment(claim)
                    } catch (failure: Throwable) {
                        segmentFailure = failure
                        failLane(failure)
                    }
                    try {
                        val spent = started.elapsedNow().inWholeNanoseconds
                        locked {
                            busy[claim.arm] = false
                            scheduler.finish(claim, spent)
                            progressLog.active(claim.arm, spent)
                        }
                    } catch (failure: Throwable) {
                        val primary = segmentFailure ?: throw failure
                        primary.suppressPortfolioFailure(failure)
                    }
                }
            } catch (failure: Throwable) {
                failLane(failure)
            }
        }

        private fun claim(lane: Int): PortfolioClaim? = locked {
            if (scheduler.workLimitReached || activeTurn?.paused(nodeBudget) == true) return@locked null
            for (decision in scheduler.retirements()) retire(decision.arm, decision.cause)
            if (remaining == 0) return@locked null
            val claim = scheduler.claim(lane, activeTurn?.cap(nodeBudget), availability) ?: return@locked null
            claim.decisionsBefore = nodeBudget?.spent ?: 0L
            busy[claim.arm] = true
            diagnostics?.onEvent?.invoke(PortfolioEvent.Selected(claim.segment, claim.arm,
                workers[claim.arm].label, claim.sliceWork))
            claim
        }

        private fun snapshot(claim: PortfolioClaim, failed: Boolean): ArmSnapshot {
            val arm = claim.arm
            val handle = handles[arm]
            val guard = if (failed) null else handle as? ReseedGuard
            val search = handle as? ResumableSearch
            return ArmSnapshot(
                canContinuePreparation = guard?.canContinuePreparation == true,
                incumbentTrialPending = guard?.incumbentTrialPending == true,
                preparationPending = failed || search?.preparationPending != false,
                bootstrapPending = (handle as? IncumbentBootstrapSearch)?.bootstrapPending == true,
                hasResumableSearch = search != null,
                canResumeDecisions = !failed && claim.continuationCeiling > 0L &&
                    search is SlicePausableSearch && !search.isDone,
                coreContinuationGrants = liveStats[arm]?.coreGuided?.continuationGrants ?: 0L,
            )
        }

        @Suppress("LongParameterList")
        fun record(
            claim: PortfolioClaim,
            stats: SolveStats?,
            cumulative: Boolean,
            newSearch: Boolean,
            work: Long,
            failed: Boolean,
            failure: Throwable?,
            phase: FailurePhase,
            turnInterrupted: Boolean = false,
        ) {
            val arm = claim.arm
            if (stats != null) {
                if (cumulative) {
                    liveStats[arm] = stats
                } else {
                    completedStats[arm] = (completedStats[arm] ?: SolveStats.EMPTY).mergedWith(stats)
                }
            }
            snapshots[arm] = snapshot(claim, failed)
            contributions?.drain { kind, origin, amount ->
                if (origin in workers.indices) scheduler.credit(origin, kind.signal, amount)
            }
            val workBefore = scheduler.chargedWork
            val settlement = scheduler.settle(claim, stats, newSearch, work, failed,
                initializationCancelled = failure is SearchInitializationCancelled,
                turnInterrupted = turnInterrupted)
            activeTurn?.let { turn ->
                val budget = nodeBudget
                val spentDecision = budget != null && budget.spent > claim.decisionsBefore
                if (budget == null || workers[arm].acceptsInstructionBudget || !spentDecision) {
                    val charged = (scheduler.chargedWork - workBefore).coerceAtLeast(0L)
                    val delta = maxOf(charged, claim.repaidWork).coerceAtLeast(if (claim.sliceWork > 0L) 1L else 0L)
                    turn.workSpent = saturatedAdd(turn.workSpent, delta)
                }
            }
            log.record(arm, work, claim.started.elapsedNow().inWholeMilliseconds, settlement.reward, failed)
            if (failed && failure != null && failure !is UnsoundnessException) log.failure(arm, failure, phase)
            settlement.retirement?.let { retire(it.arm, it.cause) }
        }

        // Call under locked.
        fun quarantine(claim: PortfolioClaim) {
            val worker = workers[claim.arm]
            log.fault(claim.arm)
            retire(claim.arm, "source-fault")
            onFault?.invoke(ArmFault(worker.label, worker.armId, checkNotNull(claim.fault)))
        }

        // Call under locked.
        fun retire(arm: Int, cause: String) {
            if (retired[arm]) return
            retired[arm] = true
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

        fun folded(): SolveStats = locked {
            val stats = (completedStats.filterNotNull() + liveStats.filterNotNull())
                .fold(SolveStats.EMPTY) { acc, snapshot -> acc.mergedWith(snapshot) }
            stats.copy(
                lp = scheduler.foldedLp(stats.lp),
                run = stats.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds),
                portfolio = log.stats(scheduler.ledger, scheduler.proofLedger).copy(
                    profile = profile, reseedStaleThreshold = reseedStaleThreshold,
                    baseSliceWork = baseSliceWork, maxSliceWork = maxSliceWork, sliceGrowth = sliceGrowth,
                    invocationNanos = epoch.elapsedNow().inWholeNanoseconds,
                ),
            )
        }

        fun closeHandle(arm: Int) {
            val handle = handles[arm] ?: return
            snapshots[arm] = ArmSnapshot()
            scheduler.handleClosed(arm)
            dispose(arm, handle)
        }

        private fun dispose(arm: Int, handle: H) {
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
                val statsFailure = final.exceptionOrNull()
                if (statsFailure != null) failure.suppressPortfolioFailure(statsFailure)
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
                        handles[i]?.let { dispose(i, it) }
                    }
                } catch (failure: Throwable) {
                    val primary = closeFailure
                    if (primary == null) closeFailure = failure else primary.suppressPortfolioFailure(failure)
                }
                handles[i] = null
            }
            if (closeFailure != null) {
                if (primaryFailure == null) throw closeFailure
                primaryFailure.suppressPortfolioFailure(closeFailure)
            }
        }
    }

    private fun retirementCause(failure: Throwable?): String = when (failure) {
        null -> "terminal"
        is SearchInitializationCancelled -> "initialization-cancelled"
        else -> "failure"
    }

    private fun instructionsFor(work: Long): Long = (work * lsInstructionsPerWork).toLong().coerceAtLeast(1L)

    // A whole segment runs until the run ends, so it has no allowance of its own.
    private fun instructionsOf(claim: PortfolioClaim): Long =
        if (claim.whole) Long.MAX_VALUE else instructionsFor(claim.sliceWork)

    private fun countedWork(claim: PortfolioClaim, stats: SolveStats?): Long {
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

    private fun countedInstructions(claim: PortfolioClaim, instructions: Double, auxiliaryWork: Long = 0L): Long {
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
    private fun segmentToken(
        worker: PortfolioWorker,
        cancellation: ExecutionControl,
        claim: PortfolioClaim,
        turn: ActiveTurn? = null,
    ): ExecutionControl {
        if (diagnostics != null || reproducible || cancellation.workScheduled()) return cancellation
        if (claim.whole) {
            val left = turn?.millisLeft() ?: Long.MAX_VALUE
            return if (left == Long.MAX_VALUE) cancellation else until(left.coerceAtLeast(1L)) or cancellation
        }
        val base = if (claim.probing && worker.acceptsInstructionBudget) probeSliceMillis else claim.sliceMillis
        val slice = turn?.let { minOf(base, it.millisLeft().coerceAtLeast(1L)) } ?: base
        return until(slice) or cancellation.shorten(remainingShare(claim))
    }

    // The offered segment deadline also bounds search after atomic handle construction.
    private fun remainingMillis(token: ExecutionControl): Long = token.deadline()?.let {
        (-it.elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L)
    } ?: Long.MAX_VALUE

    // Half the remaining time split between families, not arms: the policy shares time by family, and a share per
    // arm would chop a proof into pieces too short to finish. Each probe takes its probe-weighted share, so the
    // probes together never take more than half the run.
    private fun remainingShare(claim: PortfolioClaim): Double =
        if (claim.probing) REMAINING_SHARE * claim.probeFraction else REMAINING_SHARE / familyCount

    private fun until(millis: Long): ExecutionControl =
        ExecutionControl.until(runTimeSource.markNow() + millis.milliseconds)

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
            onProgress = onProgress,
        )
    }
}

@Suppress("TooGenericExceptionCaught")
internal fun Throwable.suppressPortfolioFailure(secondary: Throwable) {
    if (this === secondary) return
    try {
        addSuppressed(secondary)
    } catch (_: Throwable) {
        // Suppression may also allocate under heap pressure.
    }
}

// The share of the time a run has left that its arms' next segments may take together; see `Portfolio.segmentToken`.
private const val REMAINING_SHARE = 0.5

private fun ExecutionControl.alsoStoppedBy(flag: AtomicBoolean): ExecutionControl =
    withStopFlag( flag)

private fun PortfolioWorker.schedulingArm() = SchedulingArm(
    family = family,
    signals = signals,
    backtrackArm = backtrackArm,
    auxiliaryProof = auxiliaryProof,
    earlyCoreTrial = earlyCoreTrial,
    retainInitialProofCoverage = retainInitialProofCoverage,
    firstWitnessOnly = firstWitnessOnly,
    startAfterIncumbent = startAfterIncumbent,
    improvementOnly = improvementOnly,
    restartingSearch = restartingSearch,
    permitsSourceProofs = permitsSourceProofs,
    canonicalIncumbentIsCutoff = canonicalIncumbentIsCutoff,
    acceptsInstructionBudget = acceptsInstructionBudget,
    constructionNanos = constructionNanos,
)

private const val MIN_TURN_WORK = 512L

// A linear objective's value can be derived again from its coefficients. A caller's score can only be asked for again.
internal fun scoreVerifier(scorer: ObjectiveScorer): CandidateVerifier<Sample, Double?> = CandidateVerifier {
    // A point claimed without a value answers satisfaction, which no score refuses.
    val claimed = it.objective ?: return@CandidateVerifier Verification.Accepted(it)
    when (val score = scorer.incumbentScore(it.assignment)?.value) {
        null -> Verification.Rejected("the objective does not admit the reported point")
        claimed -> Verification.Accepted(it)
        else -> Verification.Rejected("objective is $score, not the claimed $claimed")
    }
}

// This result with the exact value the pool holds for its point, which its engine need not have reported.
private fun MinimizeResult.WithSample.reporting(exact: BigFraction?): MinimizeResult.WithSample = when {
    exact == null || exact == exactObjective -> this
    this is MinimizeResult.BestFound -> copy(exactObjective = exact)
    this is MinimizeResult.Optimal -> copy(exactObjective = exact)
    else -> this
}

internal interface PortfolioMinimizeHandle : SlicePausableSearch {
    fun finish(): MinimizeResult
}

internal interface PortfolioSolveHandle : ResumableSolve {
    fun finish(): SolveResult
}
