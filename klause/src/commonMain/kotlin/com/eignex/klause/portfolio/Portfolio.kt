@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.IncumbentBootstrapSearch
import com.eignex.klause.engine.InstructionSliced
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableHandle
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.UnsoundnessException
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Sample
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
import com.eignex.klause.stats.PortfolioPhase
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.earlierDeadline
import com.eignex.klause.util.orFailureOf
import com.eignex.klause.util.suppressSafely
import com.eignex.klause.util.withStopFlag
import com.eignex.klause.util.workScheduled
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.saturatedAdd
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.random.Random
import kotlin.time.ComparableTimeMark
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
 * [reseedStaleThreshold] rebuilds plateaued observable workers from the shared incumbent.
 * Complete search retains its handle (learned clauses, heuristics and traversal) and imports
 * tighter cutoffs, since a segment without improvement can advance an optimality proof.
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
    // Non-improving segments before an observable arm reseeds; turn-capped scheduled segments count
    // equivalent base work segments. Whole lanes count each positive-work return. `0` disables re-seeding.
    private val reseedStaleThreshold: Int = DEFAULT_RESEED_STALE_THRESHOLD,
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
    internal var probeSliceWork: Long = baseSliceWork
        set(value) {
            require(value > 0) { "probeSliceWork must be > 0" }
            field = value
        }
    internal var runTimeSource: TimeSource.WithComparableMarks = TimeSource.Monotonic
    internal var explicitMaxSliceWork: Boolean = maxSliceWork != DEFAULT_MAX_SLICE_WORK
    internal var reproducible: Boolean = false
    internal var workerExitReporting: Boolean = onProgress != null
    internal var invocationStarted: TimeMark? = null
    internal var nodeBudget: NodeBudget? = null
    internal var execution: PortfolioExecution? = null
    internal var reserveBeforeIncumbentOnly: Boolean = false
    internal var preIncumbentShares: DoubleArray = DoubleArray(0)
        set(value) {
            require(value.isEmpty() || value.size == workers.size) {
                "preIncumbentShares must give every arm a share"
            }
            require(value.all { it >= 0.0 }) { "preIncumbentShares must be nonnegative" }
            val combined = if (minShares.isEmpty()) value.sum()
            else workers.indices.sumOf { minShares[it] + value.getOrElse(it) { 0.0 } }
            require(combined <= 1.0) { "combined shares must be shares of one run" }
            field = value.copyOf()
        }
    internal var incumbentProbeArms: Set<Int> = emptySet()
    internal var initialProbeWeights: IntArray = intArrayOf()
        set(value) {
            require(value.isEmpty() || value.size == workers.size)
            require(value.all { it > 0 })
            field = value.copyOf()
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
    private val sharedBnbTrees = workers.mapNotNull { it.sharedPools?.bnbTrees }.distinct()

    private fun beginSharedBnbInvocation(): LongArray =
        LongArray(sharedBnbTrees.size) { sharedBnbTrees[it].beginInvocation() }

    private fun endSharedBnbInvocation(tokens: LongArray) {
        for (i in sharedBnbTrees.indices) sharedBnbTrees[i].endInvocation(tokens[i])
    }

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
        val bnbTokens = beginSharedBnbInvocation()
        val run = Schedule(cancellation, arrayOfNulls<ResumableSolve>(workers.size), reserveByNodeBudget = true)
        val verdicts = ArrayList<SolveResult>()
        var decided: SolveResult? = null

        class SolveSegment(private val claim: PortfolioClaim) : PortfolioSegment<ResumableSolve, SolveResult>() {
            private val arm = claim.arm
            private val worker = workers[arm]

            override val resultStats: SolveStats? get() = result?.stats
            override val claimsVerdict: Boolean get() = result is SolveResult.Sat || result is SolveResult.Unsat

            override fun open(token: ExecutionControl): ResumableSolve? = worker.newResumableSolve(token)

            override fun opened(handle: ResumableSolve?, failure: Throwable?) {
                claim.preparing = handle?.preparationPending == true
                if (failure == null) run.locked { run.firstQuery(arm) }
            }

            override fun resume(handle: ResumableSolve, millis: Long, opening: Boolean) {
                result = if (worker.acceptsInstructionBudget && handle is InstructionSlicedSolve) {
                    handle.runSlice(countedAllowance(claim, run.token, millis))
                } else {
                    handle.runSlice(run.token, millis, nodesFor(claim, run.activeTurn))
                }
                updateClaimPreparing(claim, handle)
            }

            override fun runToEnd(token: ExecutionControl) {
                result = worker.solve(token, instructionsOf(claim))
            }

            override fun conclude(outcome: SegmentOutcome<ResumableSolve>) {
                val r = result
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
            }

            override fun settling(outcome: SegmentOutcome<ResumableSolve>) {
                run.exits?.solved(arm, result, outcome.failure)
            }

            override fun settled(outcome: SegmentOutcome<ResumableSolve>, stats: SolveStats?) {
                if (claimsVerdict && !claim.indeterminate && decided == null) {
                    decided = result
                    run.finish()
                }
            }

            override fun retiring() {
                result?.let(verdicts::add)
            }
        }

        return object : PortfolioSolveHandle {
            private var terminal: SolveResult? = null
            private var finalStats: SolveStats? = null
            private var closed = false

            override val isDone: Boolean get() = terminal != null
            override val stats: SolveStats get() = finalStats ?: run.folded()
            override val work: Long get() = run.locked { run.scheduler.chargedWork }

            @Suppress("TooGenericExceptionCaught")
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                terminal?.let { return it }
                check(!closed) { "portfolio solve session is closed" }
                if (sliceNodes == 0L) return null
                val active = activeTurnFor(sliceMillis, sliceNodes, Cancellation.Never, run.workScheduled)
                var failure: Throwable? = null
                try {
                    run.runTurn(global, active) { runSegment(run, it, SolveSegment(it)) }
                } catch (caught: Throwable) {
                    failure = caught
                }
                if (failure != null) {
                    closeResources(failure)
                    throw failure
                }
                return if (run.stoppedBy(global)) finish() else null
            }

            override fun finish(): SolveResult {
                terminal?.let { return it }
                closeResources(null)
                val folded = stats
                val result = when (val r = decided) {
                    is SolveResult.Sat, is SolveResult.Unsat -> r.withStats(folded)

                    else -> if (run.allRetired) {
                        SolveResult.Unknown(PortfolioReduction.unsettledReason(
                            verdicts.filterIsInstance<SolveResult.Unknown>().map { it.reason },
                        ), folded)
                    } else {
                        SolveResult.Unknown(run.stopReason(), folded)
                    }
                }
                return qualify(result).also { terminal = it }
            }

            override fun close() = closeResources(null)

            private fun closeResources(primaryFailure: Throwable?) {
                if (closed) return
                closed = true
                val failure = primaryFailure.orFailureOf { run.close(primaryFailure) }
                endSharedBnbInvocation(bnbTokens)
                finalStats = run.folded()
                if (primaryFailure == null && failure != null) throw failure
            }
        }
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
        onAccepted: ((VerifiedIncumbent<Sample, V>) -> Unit)? = null,
    ): MinimizeResult =
        openMinimize(cancellation, onImprovement, incumbents, terminalCheck, onAccepted).use(::runToEnd)

    private fun runToEnd(handle: PortfolioMinimizeHandle): MinimizeResult =
        handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} ?: handle.finish()

    internal fun openMinimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)? = null,
    ): PortfolioMinimizeHandle {
        val linear = exactLinearObjective
        return if (linear == null) openMinimize(cancellation, onImprovement, PortfolioIncumbents.floating())
        else openMinimize(cancellation, onImprovement, PortfolioIncumbents.exact(linear))
    }

    @Suppress("TooGenericExceptionCaught")
    internal fun <V> openMinimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck? = null,
        onAccepted: ((VerifiedIncumbent<Sample, V>) -> Unit)? = null,
    ): PortfolioMinimizeHandle {
        val bnbTokens = beginSharedBnbInvocation()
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
        val start = runTimeSource.markNow()
        val observedCutoffs = arrayOfNulls<Double>(workers.size)
        val staleCredits = DoubleArray(workers.size)
        val callbackFailure = AtomicReference<Throwable?>(null)
        val callbackLock = Mutex(concurrent = lanes > 1)
        val pendingCallbacks = ArrayDeque<PendingImprovement<V>>()
        var unbounded: MinimizeResult.Unbounded? = null
        var exhausted = false
        var solutionsRejected = false
        var exhaustionBound = Double.NEGATIVE_INFINITY
        var gapFloor = Double.POSITIVE_INFINITY
        val stopReasons = ArrayList<TerminationReason>()
        var terminalPublished = false
        var sliceIncumbent: ((MinimizeResult.WithSample) -> Unit)? = null

        // Install a strictly-improving incumbent and credit it to `claim`'s arm. Called under the run's lock so the
        // check and install are atomic; callbacks queue in installation order and fire outside Schedule.lock under
        // `callbackLock` so slow callbacks never stall peer lanes.
        fun install(claim: PortfolioClaim, candidate: Candidate<MinimizeResult.WithSample, V>): Boolean {
            val r = qualify(candidate.assignment)
            val before = incumbent.current()
            if (!incumbents.isImproving(candidate.objective)) return false
            val worker = workers[claim.arm]
            val published = incumbent.offer(r.sample, candidate.objective)
            if (published !is Publication.Installed) return false
            claim.acceptedIncumbents++
            run.scheduler.endFeasibilityCoverage()
            run.scheduler.incumbentImproved(claim.arm)
            run.incumbentAvailable(incumbent.current()?.version ?: 0)
            if (onAccepted != null || onImprovement != null || sliceIncumbent != null) {
                pendingCallbacks.addLast(
                    PendingImprovement(published.incumbent, worker.label, worker.armId, start.elapsedNow(), r),
                )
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
            return true
        }

        fun drainCallbacks() {
            if (onAccepted == null && onImprovement == null && sliceIncumbent == null) return
            callbackLock.withLock {
                while (true) {
                    callbackFailure.load()?.let { throw it }
                    val next = run.locked { pendingCallbacks.removeFirstOrNull() } ?: break
                    try {
                        onAccepted?.invoke(next.incumbent)
                        onImprovement?.invoke(
                            AttributedImprovement(next.label, next.armId, next.elapsed, next.result),
                        )
                        sliceIncumbent?.invoke(next.result)
                    } catch (failure: Throwable) {
                        callbackFailure.compareAndSet(null, failure)
                        run.locked { pendingCallbacks.clear() }
                        run.finish()
                        throw failure
                    }
                }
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
            if (run.locked { install(claim, candidate) }) drainCallbacks()
        }

        // Offer `claim`'s arm's candidate. Re-deriving a whole assignment can cost far more than the search took to
        // find it, and on a model whose incumbents come a millisecond apart a check on each one leaves the arm
        // verifying instead of searching. So the best candidate waits, and is checked once checks have taken no more
        // than `CANDIDATE_CHECK_SHARE` of the arm's time; whatever still waits is checked as the segment ends.
        fun accept(claim: PortfolioClaim, r: MinimizeResult.WithSample) {
            if (claim.fault != null) return
            val value = incumbents.valueOf(r) ?: return
            if (!incumbents.isImproving(value)) return
            val waiting = pending[claim.arm]
            if (waiting == null || incumbents.improves(value, waiting.objective)) {
                pending[claim.arm] = Candidate(r, value)
            }
            if (incumbent.current() == null || run.workScheduled || claim.checkDue()) check(claim)
        }

        // Every incumbent an arm reads, as a cutoff or as an assignment, records the cutoff it implies, so an arm
        // that read one never has its exhaustion promoted to optimality of its own incumbent.
        fun observe(arm: Int, current: VerifiedIncumbent<Sample, V>?): Double {
            val cutoff = incumbents.bound(current)
            run.exits?.cutoff(arm, cutoff, current?.version ?: 0L)
            observedCutoffs[arm] = cutoff.takeIf(Double::isFinite)
            if (current != null) run.incumbentRead(arm, current.version)
            return cutoff
        }

        // A handle outlives the segment that opened it, so what it reads names the arm and holds no segment.
        fun openSearch(arm: Int, token: ExecutionControl): ResumableSearch? = workers[arm].newResumableSearch(
            { observe(arm, incumbent.current()) }, token, incumbent.current()?.assignment,
            IncumbentSource { incumbent.current().also { observe(arm, it) } },
        )

        class MinimizeSegment(private val claim: PortfolioClaim) :
            PortfolioSegment<ResumableSearch, MinimizeResult>() {
            private val evaluationStarted = runTimeSource.markNow()
            private val arm = claim.arm
            private val worker = workers[arm]
            private var atomicHandle = false
            private var openingConsumedSlice = false
            private var offeredMillis: Long? = null
            private var armBound: Double? = null
            private var rejectsAll = false
            private var publication: PortfolioTerminalPublication? = null

            init {
                claim.hadIncumbent = incumbent.current() != null
            }

            override val resultStats: SolveStats? get() = result?.stats
            override val claimsVerdict: Boolean
                get() = PortfolioReduction.isExhausted(result) || result is MinimizeResult.Unbounded

            // Native root setup is one operation. An expired probe must not discard a completed root.
            override fun open(token: ExecutionControl): ResumableSearch? =
                openSearch(arm, if (worker.atomicOptimizationOpening) run.token else token)

            override fun opened(handle: ResumableSearch?, failure: Throwable?) {
                atomicHandle = handle != null && worker.atomicOptimizationOpening
                claim.preparing = handle?.preparationPending == true
                if (failure == null && !atomicHandle) run.locked { run.firstQuery(arm) }
            }

            override fun resume(handle: ResumableSearch, millis: Long, opening: Boolean) {
                if (opening && atomicHandle && millis == 0L) {
                    openingConsumedSlice = true
                    claim.preparing = true
                    return
                }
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
                val nonPausableNodes = nodesFor(claim, turn)
                result = when {
                    pause != null -> {
                        val allowance = SliceAllowance(run.token, millis, claim.handleNodes, pause = pause)
                        pausable.runSlice(allowance) { accept(claim, it) }
                    }
                    worker.acceptsInstructionBudget && handle is InstructionSlicedSearch ->
                        handle.runSlice(countedAllowance(claim, run.token, millis)) { accept(claim, it) }
                    else -> handle.runSlice(run.token, millis, nonPausableNodes) { accept(claim, it) }
                }
                updateClaimPreparing(claim, handle)
            }

            // Local-search segments restart from the shared incumbent, bounded by their own counted work.
            override fun runToEnd(token: ExecutionControl) {
                for (r in worker.improvements(
                    { observe(arm, incumbent.current()) },
                    token,
                    warmStart = incumbent.current()?.assignment,
                    maxInstructions = instructionsOf(claim),
                )) {
                    result = r
                    if (r is MinimizeResult.WithSample) accept(claim, r)
                }
            }

            override fun conclude(outcome: SegmentOutcome<ResumableSearch>) {
                run.exits?.minimized(arm, result, outcome.failure)
                scorer?.takeFailure()?.let { thrown ->
                    callbackFailure.compareAndSet(null, thrown)
                    run.finish()
                }
                callbackFailure.load()?.let { throw it }
                (result as? MinimizeResult.WithSample)?.let { accept(claim, it) }
                check(claim)
                interpretExhaustion(outcome.handle as? GapBoundedSearch)
                if (result is MinimizeResult.Infeasible && incumbent.current() != null) {
                    claim.fault = "claimed infeasibility while the pool holds a verified solution"
                }
                verifyProof()
                claim.trialTime = evaluationStarted.elapsedNow()
            }

            private fun interpretExhaustion(bounded: GapBoundedSearch?) {
                // Facts any arm learned after a gap prune reach its peers, so every proof is read below the least gap
                // floor of the run.
                val runGapFloor = run.locked {
                    bounded?.gapFloor?.let { if (it < gapFloor) gapFloor = it }
                    gapFloor
                }
                // A search reporting no proof is credited the pool's gap cutoff; the pool already holds its incumbents.
                armBound = if (optimalityGap == null) observedCutoffs[arm]
                else PortfolioReduction.armExhaustionBound(bounded?.exhaustionBound,
                    optimalityGap.cutoff(incumbents.bound()), runGapFloor)
                val unrestrictedExhaustion = observedCutoffs[arm] == null &&
                    worker.family == ArmFamily.Backtrack && !worker.improvementOnly && !worker.auxiliaryProof &&
                    worker.permitsSourceProofs && worker.controlsObjectiveCutoff
                if (!unrestrictedExhaustion) return
                result = when (val completed = result) {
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
                // The arm saw every feasible point and the objective refused each, so no peer has one to find.
                rejectsAll = (result as? MinimizeResult.Unknown)?.reason == TerminationReason.SolutionsRejected
            }

            private fun verifyProof() {
                val completed = result
                val proofKind = when {
                    completed is MinimizeResult.Unbounded -> EvidenceKind.Unbounded
                    completed is MinimizeResult.Infeasible -> EvidenceKind.Infeasible
                    PortfolioReduction.isExhausted(completed) -> EvidenceKind.Bound
                    else -> return
                }
                val checkingStarted = runTimeSource.markNow()
                val completion = completed?.let { actual ->
                    worker.evidenceInvocation?.let { invocation ->
                        CompletedEngineResult.Minimize(invocation, actual,
                            executionCutoff = armBound?.takeIf(Double::isFinite))
                    }
                }
                claim.verified(evidenceVerification?.let { verifier ->
                    if (completion != null) verifier.proof(worker, proofKind, completion)
                    else Verification.Indeterminate("worker completion has no runtime invocation")
                })
                claim.checkingNanos += checkingStarted.elapsedNow().inWholeNanoseconds
            }

            override fun settling(outcome: SegmentOutcome<ResumableSearch>) {
                run.observeContinuation(claim, outcome.handle, !outcome.opening, outcome.work, offeredMillis, result,
                    outcome.failure)
                val checkingStarted = runTimeSource.markNow()
                val offered = if (!terminalPublished && !outcome.failed && claim.fault == null) {
                    terminalCheck?.check(worker, outcome.handle)
                } else null
                publication = offered
                claim.verified(offered?.verification)
                if (offered != null) claim.checkingNanos += checkingStarted.elapsedNow().inWholeNanoseconds
                claim.closedProof = !claim.indeterminate && claim.fault == null && !outcome.failed &&
                    (claimsVerdict || offered?.verification is Verification.Accepted)
            }

            override fun settled(outcome: SegmentOutcome<ResumableSearch>, stats: SolveStats?) {
                publishTerminal()
                if (claim.foundFirst) run.scheduler.startImprovementPhase()
                if (outcome.handle != null && result == null && !outcome.failed) {
                    run.scheduler.paused(claim, openingConsumedSlice, noMoves = stats?.ls?.moves?.sum == 0.0)
                    if (worker.family.observable) reseedStale(outcome.handle, outcome.work)
                }
                // A ray proves the model unbounded whatever bound the arm ran under.
                (result as? MinimizeResult.Unbounded)?.let {
                    if (!claim.indeterminate) {
                        if (unbounded == null) unbounded = it
                        run.finish()
                    }
                }
                // A clean segment exhaustion ends the run: any incumbent is optimal, else infeasible.
                if (!claim.indeterminate && PortfolioReduction.isExhausted(result)) {
                    exhausted = true
                    exhaustionBound = when (val done = result) {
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
            }

            private fun publishTerminal() {
                val offered = publication
                if (terminalPublished || offered?.verification !is Verification.Accepted) return
                try {
                    offered.accepted()
                    terminalPublished = true
                } catch (failure: Throwable) {
                    callbackFailure.compareAndSet(null, failure)
                    run.finish()
                    throw failure
                }
                run.finish()
            }

            private fun reseedStale(handle: ResumableSearch, work: Long) {
                if (incumbent.current() == null || !run.scheduler.reseedAllowed(arm)) return
                if (claim.improved) {
                    staleCredits[arm] = 0.0
                    return
                }
                if (work <= 0L || (handle as? ReseedGuard)?.canReseed == false || reseedStaleThreshold <= 0) {
                    return
                }
                staleCredits[arm] += if (!claim.whole && claim.turnCapped) {
                    minOf(work.toDouble() / baseSliceWork, 1.0)
                } else 1.0
                if (staleCredits[arm] < reseedStaleThreshold) return
                val detached = run.detachHandle(arm)
                if (detached != null) {
                    pendingReseedHandle = detached
                } else {
                    run.log.reseeded(arm)
                    diagnostics?.onEvent?.invoke(PortfolioEvent.Reseeded(arm))
                }
                staleCredits[arm] = 0.0
            }

            override fun retiring() {
                when (val stopped = result) {
                    is MinimizeResult.Unknown -> stopReasons.add(stopped.reason)
                    is MinimizeResult.BestFound -> stopReasons.add(stopped.reason)
                    else -> Unit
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

            override fun runSlice(
                allowance: SliceAllowance,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? {
                terminal?.let { return it }
                check(!closed) { "portfolio minimize session is closed" }
                val pause = allowance.pause
                if (pause.isCancelled() || allowance.nodes == 0L) return null
                val active = activeTurnFor(allowance.millis, allowance.nodes, pause, run.workScheduled)
                var failure: Throwable? = null
                sliceIncumbent = onIncumbent
                try {
                    run.runTurn(allowance.global, active) { runSegment(run, it, MinimizeSegment(it)) }
                } catch (caught: Throwable) {
                    failure = caught
                } finally {
                    sliceIncumbent = null
                }
                if (failure != null) {
                    closed = true
                    endSharedBnbInvocation(bnbTokens)
                    finalStats = run.folded()
                    throw failure
                }
                return if (run.stoppedBy(allowance.global)) finish() else null
            }

            override fun finish(): MinimizeResult {
                terminal?.let { return it }
                close()
                val folded = stats
                unbounded?.let { return qualify(it.copy(stats = folded)).also { res -> terminal = res } }
                // ExecutionControl or retirement stopped a still-open search: keep the incumbent or report Unknown.
                val current = incumbent.current()
                val standing = incumbents.projected(current)
                val stopped = when {
                    solutionsRejected -> TerminationReason.SolutionsRejected
                    run.allRetired -> PortfolioReduction.unsettledReason(stopReasons)
                    else -> run.stopReason()
                }
                val reason = PortfolioReduction.standingReason(stopped, standing != null)
                val shared = sharedObjectiveBound?.current() ?: Double.NEGATIVE_INFINITY
                val proved = minOf(maxOf(exhaustionBound, shared), gapFloor)
                val gapBound = standing?.let {
                    PortfolioReduction.gapBound(optimalityGap, it.objective, incumbents.bound(current), proved)
                }
                return qualify(PortfolioReduction.terminal(standing, dirty = !exhausted, reason, folded, gapBound))
                    .also { terminal = it }
            }

            override fun close() {
                if (closed) return
                closed = true
                try {
                    run.close()
                } finally {
                    endSharedBnbInvocation(bnbTokens)
                    finalStats = run.folded()
                }
            }
        }
    }

    // Opens or resumes `claim`'s arm, or runs an arm without a handle to its end, records the work and credit and
    // retires an arm with nothing left to run. `segment` supplies what satisfaction and minimization do differently.
    private fun <H : ResumableHandle, R : Any> runSegment(
        run: Schedule<H>,
        claim: PortfolioClaim,
        segment: PortfolioSegment<H, R>,
    ) {
        val arm = claim.arm
        val worker = workers[arm]
        val opening = run.handles[arm] == null
        val materializationStart = runTimeSource.markNow()
        val materializationFailure = if (opening) {
            runCatching { worker.ensureMaterialized() }.exceptionOrNull()
        } else {
            null
        }
        if (opening) claim.materializationNanos = materializationStart.elapsedNow().inWholeNanoseconds
        val armToken = segmentToken(worker, run.token, claim, run.activeTurn)
        val setup = runTimeSource.markNow()
        val opened = if (materializationFailure != null) {
            Result.failure(materializationFailure)
        } else {
            runCatching { run.handles[arm] ?: segment.open(armToken)?.also { run.handles[arm] = it } }
        }
        val handle = opened.getOrNull()
        val openingFailure = opened.exceptionOrNull()
        if (opening && (handle != null || openingFailure != null)) {
            run.recordOpening(claim, setup.elapsedNow(), handle?.initialWork, openingFailure)
        }
        segment.opened(handle, openingFailure)
        val failure: Throwable?
        val work: Long
        if (openingFailure != null) {
            failure = openingFailure
            work = (openingFailure as? SearchInitializationCancelled)?.work ?: 0L
        } else if (handle != null) {
            val counted = worker.acceptsInstructionBudget
            val workBefore = handle.work - if (opening) handle.initialWork else 0L
            val auxiliaryBefore = auxiliaryWorkOf(handle)
            val instructionsBefore = if (counted) chargedInstructionsOf(handle) else 0L
            failure = runCatching { segment.resume(handle, remainingMillis(armToken), opening) }.exceptionOrNull()
            claim.preparationPendingAfter = handle.preparationPending
            claim.repaidWork = (handle as? SliceWorkAccounting)?.repaidWork ?: 0L
            work = if (counted) {
                countedInstructions(
                    claim, (chargedInstructionsOf(handle) - instructionsBefore).toDouble(),
                    auxiliaryWorkOf(handle) - auxiliaryBefore,
                )
            } else {
                handle.work - workBefore
            }
        } else {
            require(diagnostics == null || worker.acceptsInstructionBudget) {
                "diagnostic scheduling requires a counted or resumable worker: ${worker.label}"
            }
            failure = runCatching { segment.runToEnd(armToken) }.exceptionOrNull()
            work = countedWork(claim, segment.resultStats)
        }
        val outcome = SegmentOutcome(handle, opening, work, failure)
        // A failing arm leaves the others to answer; an unsound one answered wrongly, so it is quarantined too.
        if (failure is UnsoundnessException) claim.fault = failure.message
        segment.conclude(outcome)
        settleSegment(run, claim, segment, outcome, openingFailure)
    }

    @Suppress("TooGenericExceptionCaught")
    private fun <H : ResumableHandle, R : Any> settleSegment(
        run: Schedule<H>,
        claim: PortfolioClaim,
        segment: PortfolioSegment<H, R>,
        outcome: SegmentOutcome<H>,
        openingFailure: Throwable?,
    ) {
        val arm = claim.arm
        val handle = outcome.handle
        val failure = outcome.failure
        var pendingDisposals: MutableList<DetachedHandle<H>>? = null
        fun deferDispose(detached: DetachedHandle<H>?) {
            if (detached != null) {
                (pendingDisposals ?: ArrayList<DetachedHandle<H>>(1).also { pendingDisposals = it }).add(detached)
            }
        }
        var faultToReport: ArmFault? = null
        var lockFailure: Throwable? = null
        try {
            run.locked {
                segment.settling(outcome)
                val stats = handle?.stats ?: (failure as? SearchInitializationCancelled)?.stats
                    ?: segment.resultStats
                deferDispose(
                    run.record(
                        claim,
                        stats,
                        cumulative = handle != null,
                        newSearch = outcome.opening,
                        work = outcome.work,
                        failed = outcome.failed,
                        failure = failure,
                        phase = when {
                            openingFailure != null -> FailurePhase.Opening
                            handle != null -> FailurePhase.Slice
                            else -> FailurePhase.OneShot
                        },
                        turnInterrupted = segment.result == null &&
                            run.activeTurn?.let { claim.turnCapped || it.paused(nodeBudget) } == true,
                    ),
                )
                if (claim.fault != null) {
                    faultToReport = run.quarantine(claim) { deferDispose(it) }
                    return@locked
                }
                segment.settled(outcome, stats)
                segment.takePendingReseedHandle()?.let {
                    deferDispose(DetachedHandle(arm, it, reseed = true))
                }
                // An arm that threw is retired like one that finished: rescheduling it would only fail again.
                if (failure != null || (handle != null && segment.result != null) ||
                    (claim.indeterminate && segment.claimsVerdict)
                ) {
                    segment.retiring()
                    deferDispose(run.retire(arm, retirementCause(failure)))
                }
            }
        } catch (caught: Throwable) {
            lockFailure = caught
            throw caught
        } finally {
            val disposals = pendingDisposals
            if (disposals != null) {
                if (lockFailure != null) {
                    try {
                        run.disposeDetached(disposals)
                    } catch (disposalFailure: Throwable) {
                        lockFailure.suppressSafely(disposalFailure)
                    }
                } else {
                    run.disposeDetached(disposals)
                }
            }
        }
        faultToReport?.let { onFault?.invoke(it) }
    }

    private fun updateClaimPreparing(claim: PortfolioClaim, handle: ResumableHandle) {
        claim.preparing = when {
            (handle as? SlicePreparation)?.slicePreparationOnly == true -> true
            !handle.preparationPending -> false
            else -> claim.preparing
        }
    }

    private fun verifyWitness(worker: PortfolioWorker, sample: Sample, value: Double?): Verification<Sample, Double?> {
        evidenceVerification?.let { return it.witness(worker, sample, value) }
        val reason = witnessCheck?.refute(sample, value)
        return if (reason == null) Verification.Accepted(Candidate(sample, value)) else Verification.Rejected(reason)
    }

    private fun nodesFor(claim: PortfolioClaim, turn: ActiveTurn?): Long = when {
        turn == null -> claim.handleNodes
        claim.handleNodes < 0L -> turn.decisionsLeft(nodeBudget)
        else -> minOf(claim.handleNodes, turn.decisionsLeft(nodeBudget))
    }

    private class PendingImprovement<V>(
        val incumbent: VerifiedIncumbent<Sample, V>,
        val label: String,
        val armId: Int,
        val elapsed: Duration,
        val result: MinimizeResult.WithSample,
    )

    private class DetachedHandle<H : ResumableHandle>(
        val arm: Int,
        val handle: H,
        val reseed: Boolean = false,
    )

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
    private inner class Schedule<H : ResumableHandle>(
        private val cancellation: ExecutionControl,
        val handles: Array<H?>,
        reserveByNodeBudget: Boolean = false,
    ) {
        private val observedContinuations = if (onProgress == null) null else BooleanArray(workers.size)
        val exits = if (workerExitReporting) onProgress?.let { PortfolioExitObservations(workers.size) } else null

        fun recordOpening(
            claim: PortfolioClaim,
            elapsed: Duration,
            initialWork: Long?,
            failure: Throwable?,
        ) {
            val cancelled = failure as? SearchInitializationCancelled
            claim.initializationNanos = elapsed.inWholeNanoseconds
            claim.initializationWork = initialWork ?: cancelled?.work ?: 0L
            log.initialized(claim.arm, elapsed.inWholeMilliseconds, claim.initializationWork, cancelled != null)
        }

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

        private val started = runTimeSource.markNow()
        private val epoch = invocationStarted ?: started
        private val lock = Mutex(concurrent = lanes > 1)
        private val stopped = AtomicBoolean(false)

        val workScheduled: Boolean = diagnostics != null || reproducible || cancellation.workScheduled()
        private val turnExecution = execution ?: PortfolioExecution()
        private var sliceGlobal: ExecutionControl = ExecutionControl.Never
        private val external = object : ExecutionControl() {
            override val workScheduled: Boolean = this@Schedule.workScheduled
            override fun isCancelled(): Boolean =
                cancellation() || sliceGlobal() || turnExecution.active?.isCancelled == true
            override fun deadline(): ComparableTimeMark? {
                if (this@Schedule.workScheduled) return null
                return earlierDeadline(cancellation.deadline(), sliceGlobal.deadline())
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
                SliceLimits(
                    baseSliceMillis,
                    maxSliceMillis,
                    baseSliceWork,
                    maxSliceWork,
                    sliceGrowth,
                    probeMillis = minOf(baseSliceMillis, probeSliceMillis),
                    probeWork = minOf(baseSliceWork, probeSliceWork),
                    explicitMaxWork = explicitMaxSliceWork || maxSliceWork != DEFAULT_MAX_SLICE_WORK,
                ),
                runTimeSource, lanes, workScheduled, diagnostics, profile, phaseRetention, minShares,
                preIncumbentShares = preIncumbentShares,
                reserveBeforeIncumbentOnly = reserveBeforeIncumbentOnly,
                reserveByNodeBudget = reserveByNodeBudget,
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

        fun stoppedBy(global: ExecutionControl): Boolean = isFinished || token() || global() || workLimitReached

        // Why a run with arms still open ended without a verdict.
        fun stopReason(): TerminationReason = when {
            cancellation.deadline()?.hasPassedNow() == true || token.deadline()?.hasPassedNow() == true ->
                TerminationReason.Timeout
            workLimitReached || nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
            else -> TerminationReason.Cancelled
        }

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
                    worker.onSharingImport = { channel, cursor, count ->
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
                turnExecution.run(lanes) { lane(it, segment) }
            } catch (caught: Throwable) {
                failure = caught
            } finally {
                activeTurn = null
                sliceGlobal = ExecutionControl.Never
            }
            val firstLaneFailure = laneFailure.load()
            if (firstLaneFailure != null) {
                if (failure != null) firstLaneFailure.suppressSafely(failure)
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
            // The lanes have joined. Open handles hold the immutable indexes they still need.
            for (worker in workers) {
                worker.nativeProjection?.releaseNativeWatchSeed()
                worker.sharedPropagationIndexes?.release()
            }
            var failure = primaryFailure.orFailureOf { closeAll(primaryFailure) }
            for (worker in workers) {
                worker.onSharingImport = null
                worker.onLifecycle = null
            }
            if (startedRun) {
                failure = failure.orFailureOf {
                    val finished = PortfolioEvent.Finished(when {
                        failure != null -> "failure"
                        stopped.load() && remaining > 0 -> "completed"
                        remaining == 0 -> "retired"
                        workLimitReached -> "work-limit"
                        else -> "external-stop"
                    }, locked { scheduler.chargedWork })
                    diagnostics?.onEvent?.invoke(finished)
                    onProgress?.invoke(finished)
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
                        primary.suppressSafely(failure)
                    }
                }
            } catch (failure: Throwable) {
                failLane(failure)
            }
        }

        private fun claim(lane: Int): PortfolioClaim? {
            var pending: MutableList<DetachedHandle<H>>? = null
            var claimed: PortfolioClaim? = null
            var primaryFailure: Throwable? = null
            try {
                claimed = locked {
                    if (scheduler.workLimitReached || activeTurn?.paused(nodeBudget) == true) return@locked null
                    for (decision in scheduler.retirements()) {
                        val detached = retire(decision.arm, decision.cause)
                        if (detached != null) {
                            (pending ?: ArrayList<DetachedHandle<H>>(1).also { pending = it }).add(detached)
                        }
                    }
                    if (remaining == 0) return@locked null
                    val claim = scheduler.claim(lane, activeTurn?.cap(nodeBudget)) ?: return@locked null
                    claim.decisionsBefore = nodeBudget?.spent ?: 0L
                    busy[claim.arm] = true
                    diagnostics?.onEvent?.invoke(
                        PortfolioEvent.Selected(claim.segment, claim.arm, workers[claim.arm].label, claim.sliceWork),
                    )
                    claim
                }
            } catch (caught: Throwable) {
                primaryFailure = caught
                throw caught
            } finally {
                val disposals = pending
                if (disposals != null) {
                    if (primaryFailure != null) {
                        try {
                            disposeDetached(disposals)
                        } catch (disposalFailure: Throwable) {
                            primaryFailure.suppressSafely(disposalFailure)
                        }
                    } else {
                        try {
                            disposeDetached(disposals)
                        } catch (disposalFailure: Throwable) {
                            if (claimed != null) locked { busy[claimed.arm] = false }
                            throw disposalFailure
                        }
                    }
                }
            }
            return claimed
        }

        private fun snapshot(claim: PortfolioClaim, failed: Boolean): ArmSnapshot {
            val arm = claim.arm
            val handle = handles[arm]
            val guard = if (failed) null else handle as? ReseedGuard
            // The scheduler reads preparationPending for minimization only; this cast alone keeps a satisfaction
            // handle's value from it.
            val search = handle as? ResumableSearch
            return ArmSnapshot(
                canContinuePreparation = guard?.canContinuePreparation == true,
                preparationPending = failed || search?.preparationPending != false,
                bootstrapPending = (handle as? IncumbentBootstrapSearch)?.bootstrapPending == true,
                hasResumableSearch = search != null,
                hasResumableHandle = handle != null,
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
        ): DetachedHandle<H>? {
            val arm = claim.arm
            if (stats != null) {
                if (cumulative) {
                    liveStats[arm] = stats
                } else {
                    complete(arm, stats)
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
            return settlement.retirement?.let { retire(it.arm, it.cause) }
        }

        // Call under locked.
        fun quarantine(claim: PortfolioClaim, deferDispose: (DetachedHandle<H>?) -> Unit): ArmFault? {
            val worker = workers[claim.arm]
            log.fault(claim.arm)
            deferDispose(retire(claim.arm, "source-fault"))
            return onFault?.let { ArmFault(worker.label, worker.armId, checkNotNull(claim.fault)) }
        }

        // Call under locked. Returns any detached handle so callers close it outside `Schedule.lock`.
        fun retire(arm: Int, cause: String): DetachedHandle<H>? {
            if (retired[arm]) return null
            retired[arm] = true
            lifecycle(arm, PortfolioLifecycleKind.RETIRED)
            emitExit(arm, cause)
            diagnostics?.onEvent?.invoke(PortfolioEvent.Retired(arm))
            remaining--
            val detached = detachHandle(arm)?.let { DetachedHandle(arm, it, reseed = false) }
            if (remaining == 0) finish()
            return detached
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

        // Call under locked. Retires the handle reference so it can be closed outside `Schedule.lock`.
        fun detachHandle(arm: Int): H? {
            val handle = handles[arm] ?: return null
            handles[arm] = null
            snapshots[arm] = ArmSnapshot()
            scheduler.handleClosed(arm)
            return handle
        }

        // Closes detached handles outside `Schedule.lock` and folds their final stats back under `Schedule.lock`.
        fun disposeDetached(detached: List<DetachedHandle<H>>) {
            var primaryFailure: Throwable? = null
            for (item in detached) {
                val closingStarted = runTimeSource.markNow()
                val closed = runCatching { item.handle.close() }
                val elapsedNanos = closingStarted.elapsedNow().inWholeNanoseconds
                val final = runCatching { item.handle.stats }
                val failure = closed.exceptionOrNull()?.also { f ->
                    final.exceptionOrNull()?.let(f::suppressSafely)
                } ?: final.exceptionOrNull()
                locked {
                    progressLog.disposed(item.arm, elapsedNanos)
                    val stats = final.getOrNull() ?: liveStats[item.arm]
                    if (stats != null) complete(item.arm, stats)
                    liveStats[item.arm] = null
                    if (item.reseed) {
                        if (failure != null) {
                            log.failure(item.arm, failure, FailurePhase.Close)
                            retire(item.arm, "close-failure")
                        } else {
                            log.reseeded(item.arm)
                            diagnostics?.onEvent?.invoke(PortfolioEvent.Reseeded(item.arm))
                        }
                    }
                }
                if (!item.reseed && failure != null) {
                    if (primaryFailure == null) primaryFailure = failure else primaryFailure.suppressSafely(failure)
                }
            }
            if (primaryFailure != null) throw primaryFailure
        }

        private fun complete(arm: Int, stats: SolveStats) {
            completedStats[arm] = (completedStats[arm] ?: SolveStats.EMPTY).mergedWith(stats)
        }

        private fun dispose(arm: Int, handle: H) {
            val closingStarted = runTimeSource.markNow()
            val closed = runCatching { handle.close() }
            progressLog.disposed(arm, closingStarted.elapsedNow().inWholeNanoseconds)
            val final = runCatching { handle.stats }
            // Closing can finalize counters; each handle contributes its last snapshot exactly once.
            val stats = final.getOrNull() ?: liveStats[arm]
            if (stats != null) complete(arm, stats)
            liveStats[arm] = null
            handles[arm] = null
            val failure = closed.exceptionOrNull()
            if (failure != null) {
                val statsFailure = final.exceptionOrNull()
                if (statsFailure != null) failure.suppressSafely(statsFailure)
                throw failure
            }
            final.getOrThrow()
        }

        private fun closeAll(primaryFailure: Throwable?) {
            var closeFailure: Throwable? = null
            for (i in handles.indices) {
                closeFailure = closeFailure.orFailureOf {
                    try {
                        if (!retired[i]) {
                            lifecycle(i, PortfolioLifecycleKind.RETIRED)
                            emitExit(i, if (primaryFailure == null) "invocation-close" else "invocation-failure")
                        }
                    } finally {
                        handles[i]?.let { dispose(i, it) }
                    }
                }
                handles[i] = null
            }
            if (closeFailure != null) {
                if (primaryFailure == null) throw closeFailure
                primaryFailure.suppressSafely(closeFailure)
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

    private fun countedAllowance(claim: PortfolioClaim, global: ExecutionControl, millis: Long) =
        SliceAllowance(global, millis, claim.handleNodes, instructionsOf(claim), lsInstructionsPerWork)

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

    private fun chargedInstructionsOf(handle: ResumableHandle): Long =
        (handle as? InstructionSliced)?.chargedInstructions ?: handle.stats.ls.moves.sum.toLong()

    private fun auxiliaryWorkOf(handle: ResumableHandle): Long = (handle as? InstructionSliced)?.auxiliaryWork ?: 0L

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
        val base = if (claim.probing && worker.acceptsInstructionBudget) {
            minOf(claim.sliceMillis, probeSliceMillis)
        } else {
            claim.sliceMillis
        }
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
        if (claim.probing) SEGMENT_REMAINING_SHARE * claim.probeFraction else SEGMENT_REMAINING_SHARE / familyCount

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
            reseedStaleThreshold: Int = DEFAULT_RESEED_STALE_THRESHOLD,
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

private fun ExecutionControl.alsoStoppedBy(flag: AtomicBoolean): ExecutionControl =
    withStopFlag( flag)

private fun PortfolioWorker.schedulingArm() = SchedulingArm(
    family = family,
    signals = signals,
    backtrackArm = backtrackArm,
    auxiliaryProof = auxiliaryProof,
    leads = leads,
    advance = advance,
    earlyCoreTrial = earlyCoreTrial,
    retainInitialProofCoverage = retainInitialProofCoverage,
    firstWitnessOnly = firstWitnessOnly,
    startAfterIncumbent = startAfterIncumbent,
    improvementOnly = improvementOnly,
    standbyForLp = standbyForLp,
    restartingSearch = restartingSearch,
    permitsSourceProofs = permitsSourceProofs,
    acceptsInstructionBudget = acceptsInstructionBudget,
    constructionNanos = constructionNanos,
    restartingSearchProvider = { restartingSearch },
    constructionNanosProvider = { constructionNanos },
)

// A linear objective's value can be derived again from its coefficients. A caller's score can only be asked for again.
internal fun scoreVerifier(scorer: ObjectiveScorer): CandidateVerifier<Sample, Double?> = CandidateVerifier {
    // A point claimed without a value answers satisfaction, which no score refuses.
    val claimed = it.objective ?: return@CandidateVerifier Verification.Accepted(it)
    when (val score = scorer.incumbentScore(it.assignment)) {
        null -> Verification.Rejected("the objective does not admit the reported point")
        claimed -> Verification.Accepted(it)
        else -> Verification.Rejected("objective is $score, not the claimed $claimed")
    }
}

internal interface PortfolioMinimizeHandle : SlicePausableSearch {
    fun finish(): MinimizeResult
}

internal interface PortfolioSolveHandle : ResumableSolve {
    fun finish(): SolveResult
}
