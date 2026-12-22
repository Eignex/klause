package com.eignex.klause.backtrack

import com.eignex.klause.compile.CompiledSchema
import com.eignex.klause.compile.compile
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solver.Optimizer
import com.eignex.klause.solver.PullSearchStream
import com.eignex.klause.solver.RepairSearch
import com.eignex.klause.solver.RepairSearchStep
import com.eignex.klause.solver.ResumableOptimizer
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.ResumableSolver
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchStream
import com.eignex.klause.solver.SharedRootLpPoint
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.Solver
import com.eignex.klause.solver.SourceStrategy
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SampleResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.terminationReason
import com.eignex.klause.solver.withLifetime
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.random.Random
import kotlin.time.ComparableTimeMark

/**
 * Complete depth-first search over a `Problem`'s assignment space, driven by propagation
 * via [PropagationSession]. Variable selection and value selection are plug-in heuristics
 * via [BacktrackParams.variableSelector] / [BacktrackParams.valueSelector].
 *
 *  - [solve] — first witness as [SolveResult.Sat], [SolveResult.Unsat] when the tree is
 *    fully explored, [SolveResult.Unknown] on [BacktrackParams.maxDecisions] exhaustion.
 *  - [samples] — independent randomized solves, one model per yield; duplicates are possible.
 *  - [enumerate] — distinct models from one DFS traversal, with an optional rolling-window
 *    Hamming-distance filter.
 *  - [minimize] — branch-and-bound over a [LinearObjective], or over any [Objective] by its score alone.
 *    Complete but exponential.
 *
 *  Complete enumeration on `n` unpinned bools walks up to `2^n` branches. Use
 *  [BacktrackParams.maxDecisions] to cap exploration on large problems.
 */
class BacktrackSolver internal constructor(
    override val problem: BakedProblem,
    internal val lpSolveContext: LpSolveContext,
    private val nativeProjection: PropagationProblem? = null,
    internal val scopeFirstIntegerRow: Boolean = false,
) : Solver<BacktrackParams>,
    Optimizer<BacktrackParams>,
    ResumableOptimizer<BacktrackParams>,
    ResumableSolver<BacktrackParams> {

    /** Solve a baked problem whose LP deductions are certified exactly. */
    constructor(problem: BakedProblem) : this(problem, LpSolveContext.Production)

    internal fun propagationProjection(nativeSat: Boolean, model: BakedProblem = problem): PropagationProblem =
        if (nativeSat && nativeProjection?.isNativeSatEligible == true && nativeProjection.problem === model) {
            nativeProjection
        } else {
            PropagationProblem(model)
        }

    internal var sharedPropagationIndexes: SharedPropagationIndexes? = null
    internal var sharedRootLpPoint: SharedRootLpPoint? = null

    /** Source-aware construction retaining the original model. */
    companion object {
        /** Select this strategy with shared source preparation and exact witness completion. */
        fun source(problem: Problem): SourceStrategy = SourceStrategy(problem, FiniteEngine.BACKTRACK)

        /** Select this strategy for the original compiled source, including continuous products. */
        fun source(compiled: CompiledSchema): SourceStrategy =
            SourceStrategy(compiled.sourceBinding.originalProblem, FiniteEngine.BACKTRACK, compiled)

        /** Compile once and select this strategy for the resulting original source. */
        fun source(schema: VariableSchema): SourceStrategy = source(schema.compile())
    }

    /** Open a stateful session retaining root-valid learned clauses, branching activities, and LP basis state. */
    override fun session(): BacktrackSession = BacktrackSession(this)

    /** Solve once and return a [SolveResult]. */
    fun solve(): SolveResult = solve(BacktrackParams())

    /** Draw a single diverse sample, or null if none exists. */
    fun sample(): SampleResult = sample(BacktrackParams())

    /** Lazily draw diverse samples. */
    fun samples(): Sequence<Sample> = samples(BacktrackParams())

    /** Lazily enumerate distinct models. */
    fun enumerate(): Sequence<Sample> = enumerate(BacktrackParams())

    /** Optimise against [objective] under the hard constraints. */
    fun minimize(objective: LinearObjective): MinimizeResult = minimize(objective, BacktrackParams())

    /** Optimise against the score of [objective] under the hard constraints. */
    fun minimize(objective: Objective): MinimizeResult = minimize(objective, BacktrackParams())

    /**
     * Open an explicit-state, pausable branch-and-bound over [objective]. See [ResumableSearch].
     * [BacktrackParams.cancellation] bounds construction, while a separately bound lifetime token persists.
     */
    override fun resumable(objective: LinearObjective, params: BacktrackParams): ResumableSearch =
        if (hasAtomicOptimizationOpening(params)) {
            ResumableMinimize(this, objective, params)
        } else {
            PreparingMinimize(this, objective, params)
        }

    /** As the [LinearObjective] overload, for an [objective] known by its score; see [minimize]. */
    fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch =
        if (objective is LinearObjective) {
            resumable(objective, params)
        } else {
            ResumableScoredMinimize(this, objective, params)
        }

    internal fun hasAtomicOptimizationOpening(params: BacktrackParams): Boolean =
        (params.nativeSat ?: true) && params.componentFactory == null && propagationProjection(true).isNativeSatEligible

    // One persistent ResumableMinimize, rebound per LNS fragment above a stable root, so its learned clauses,
    // integer rows and LP relaxation survive across fragments. The fragment cutoff replaces params'
    // objectiveBoundSupplier.
    @Suppress("TooGenericExceptionCaught") // the repair owner must preserve arbitrary primary and cleanup failures
    internal fun openRepair(
        objective: LinearObjective, params: BacktrackParams, deferredPreparation: Boolean = false,
    ): RepairSearch {
        var activeCutoff = Double.POSITIVE_INFINITY
        var activeExactCutoff: BigFraction? = null
        var exactCompletion = false
        var activeCancellation = params.cancellation
        val handleCancellation = object : ExecutionControl() {
            override fun isCancelled(): Boolean = activeCancellation()
            override fun deadline(): ComparableTimeMark? = activeCancellation.deadline()
            override val accounting get() = activeCancellation.accounting
            override val admission get() = admissionFrom(activeCancellation)
            override val workScheduled get() = activeCancellation.workScheduled
            override val stopPolling get() = if (deferredPreparation) activeCancellation.stopPolling else null
        }
        val handle = ResumableMinimize(
            this,
            objective,
            params.copy(assumptions = Assumptions.None, objectiveBoundSupplier = { activeCutoff },
                sharedIncumbents = null,
                cancellation = handleCancellation.withLifetime(handleCancellation)),
            rebindable = true,
            exactObjectiveBoundSupplier = { activeExactCutoff.takeIf { exactCompletion } },
            ownsWorkDebt = !deferredPreparation,
            deferredInstallation = deferredPreparation,
        )
        return object : RepairSearch {
            private var started = false
            private var closed = false
            private var best: Sample? = null
            private var terminal: RepairSearchStep? = null
            private var preparationSteps = 0L
            override val stats: SolveStats get() = handle.stats
            override val work: Long get() = saturatedAdd(handle.work, preparationSteps)

            override fun prepare(cancellation: ExecutionControl, work: Long): Boolean {
                if (!deferredPreparation) return true
                activeCancellation = params.cancellation.withAccounting(cancellation) or cancellation
                preparationSteps = saturatedAdd(preparationSteps, handle.prepareRepair(activeCancellation, work))
                return handle.repairInstalled
            }

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                beginFragment(assumptions, decisionBudget, cutoff, BigFraction.ofDouble(cutoff), false, cancellation)
            }

            override fun beginExact(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: BigFraction,
                cancellation: ExecutionControl,
                work: Long,
            ): Boolean =
                beginFragment(assumptions, decisionBudget,
                    SourceObjectiveScore(cutoff.toDouble(), cutoff).pruningBound, cutoff, true, cancellation, work)

            private fun beginFragment(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                exactCutoff: BigFraction?,
                requireExactCompletion: Boolean,
                cancellation: ExecutionControl,
                work: Long = -1L,
            ): Boolean {
                try {
                    check(!closed) { "repair search is closed" }
                    require(decisionBudget >= 0L)
                    val monotone = if (exactCutoff != null && activeExactCutoff != null) {
                        exactCutoff <= checkNotNull(activeExactCutoff)
                    } else if (exactCutoff == null && cutoff == Double.POSITIVE_INFINITY) {
                        activeExactCutoff == null && activeCutoff == Double.POSITIVE_INFINITY
                    } else cutoff <= activeCutoff
                    require(!cutoff.isNaN() && monotone) {
                        "repair objective cutoff must be non-increasing"
                    }
                    activeCutoff = cutoff
                    activeExactCutoff = exactCutoff
                    exactCompletion = requireExactCompletion
                    activeCancellation = params.cancellation.withAccounting(cancellation) or cancellation
                    if (deferredPreparation && !handle.advanceRepairBinding(assumptions, decisionBudget, work)) {
                        started = false
                        return false
                    }
                    if (!deferredPreparation) handle.rebind(assumptions, decisionBudget)
                    best = null
                    terminal = null
                    started = true
                    return true
                } catch (failure: Throwable) {
                    closed = true
                    try {
                        handle.close()
                    } catch (closeFailure: Throwable) {
                        failure.addSuppressed(closeFailure)
                    }
                    throw failure
                }
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long): RepairSearchStep {
                terminal?.let { return it }
                check(!closed) { "repair search is closed" }
                check(started) { "no repair fragment has been started" }
                if (activeCancellation()) {
                    if (deferredPreparation) return RepairSearchStep(best, null)
                    return RepairSearchStep(best, TerminationReason.Cancelled).also { terminal = it }
                }
                val result = handle.runSlice(cancellation, millis, work) { best = it.sample }
                val reason = when {
                    !deferredPreparation && activeCancellation() -> TerminationReason.Cancelled
                    result is MinimizeResult.BestFound -> result.reason
                    result is MinimizeResult.Unknown -> result.reason
                    result is MinimizeResult.Unbounded -> TerminationReason.Unsupported
                    result != null -> TerminationReason.SearchExhausted
                    else -> null
                }
                return RepairSearchStep(best, reason).also { if (reason != null) terminal = it }
            }

            override fun close() {
                if (closed) return
                closed = true
                handle.close()
            }
        }
    }

    internal fun openBooleanProof(params: BacktrackParams): BooleanSatisfactionRepair =
        BooleanSatisfactionRepair(this, params)

    override fun describe(params: BacktrackParams): String {
        val lp = params.lpConfig?.let { "config" }
            ?: if (params.lpPlan.bounding) "bounding${if (params.lpPlan.variableShaving) "+shave" else ""}" else "off"
        return """
            backtrack
              seed:        ${params.randomSeed ?: "auto"}
              var-select:  ${params.variableSelector::class.simpleName}
              val-select:  ${params.valueSelector::class.simpleName}
              luby:        ${params.lubyRestartBase ?: "off"}
              max-learned: ${params.maxLearnedClauses ?: "unbounded"}
              lp:          $lp
              lp-pricing:  ${params.zeroObjectivePricing.name.lowercase().replace('_', '-')}
        """.trimIndent()
    }

    override fun solve(params: BacktrackParams): SolveResult {
        val sink = SolveStatsSink(backend = "backtrack")
        sink.start()
        return CpSatisfactionTraversal(problem, params, sink, lpSolveContext, singleModel = true).use { traversal ->
            val outcome = checkNotNull(traversal.next()) { "an unsliced traversal never pauses" }
            verdictOf(outcome, params.assumptions, sink)
        }
    }

    /** Open a satisfaction search that pauses and resumes across slices. See [ResumableSolve]. */
    override fun resumableSolve(params: BacktrackParams): ResumableSolve = ResumableSatisfaction(this, params)

    internal fun verdictOf(
        outcome: SearchOutcome,
        assumptions: Assumptions,
        sink: SolveStatsSink,
        finish: Boolean = true,
    ): SolveResult {
        if (finish) sink.stop()
        val stats = sink.snapshot()
        return when (outcome) {
            // Propagation and the selected source checks decided the leaf; nothing re-derives it.
            is SearchOutcome.Found -> SolveResult.Sat(outcome.sample, stats)

            is SearchOutcome.Exhausted ->
                if (outcome.indeterminate) {
                    // An uncertified continuous leaf leaves the tree not provably infeasible.
                    SolveResult.Unknown(outcome.stopCause.terminationReason(), stats)
                } else {
                    SolveResult.Unsat(
                        core = outcome.core,
                        stats = stats,
                        assumptionCore =
                        projectTouchedToAssumptions(assumptions, outcome.touchedAssumptionLevels),
                    )
                }

            is SearchOutcome.BudgetCapped -> {
                sink.timedOut = true
                SolveResult.Unknown(outcome.stopCause?.terminationReason() ?: TerminationReason.BudgetExhausted,
                    sink.snapshot())
            }
        }.withSourceSemantics(problem.semantics)
    }

    /**
     * Independent random samples, with replacement: each yield is a fresh search from the root on a new
     * [PropagationSession] with its own seed. A fixed [BacktrackParams.randomSeed] makes the sequence
     * reproducible. Duplicates are not filtered; use [enumerate] for distinct models.
     *
     * The sequence is infinite for a feasible problem; it ends early only when a run returns
     * [SolveResult.Unsat] or [SolveResult.Unknown].
     */
    override fun samples(params: BacktrackParams): Sequence<Sample> = sequence {
        var seed = params.randomSeed ?: Random.Default.nextLong()
        while (true) {
            val perCall = params.copy(randomSeed = seed)
            when (val r = solveOnce(perCall)) {
                is SolveResult.Sat -> yield(r.assignment)
                is SolveResult.Unsat -> return@sequence
                is SolveResult.Unknown -> return@sequence
            }
            // Deterministic LCG advance: the same parent seed reproduces the same sample sequence.
            seed = seed * 6364136223846793005L + 1442695040888963407L
        }
    }

    private fun solveOnce(params: BacktrackParams): SolveResult =
        CpSatisfactionTraversal(problem, params, null, lpSolveContext).use { traversal ->
            when (val outcome = checkNotNull(traversal.next()) { "an unsliced traversal never pauses" }) {
                is SearchOutcome.Found -> SolveResult.Sat(outcome.sample)

                // An undecided leaf cannot establish exhaustion of the source.
                is SearchOutcome.Exhausted -> if (outcome.indeterminate) {
                    SolveResult.Unknown(outcome.stopCause.terminationReason())
                } else {
                    SolveResult.Unsat(outcome.core)
                }

                is SearchOutcome.BudgetCapped -> SolveResult.Unknown(
                    outcome.stopCause?.terminationReason() ?: TerminationReason.BudgetExhausted)
            }
        }.withSourceSemantics(problem.semantics)

    /**
     * Distinct models from one depth-first traversal. Given enough budget, every feasible assignment is yielded
     * exactly once; the optional rolling Hamming-distance window adds spacing between yields.
     */
    override fun enumerate(params: BacktrackParams): Sequence<Sample> = sequence {
        for (outcome in enumerationOutcomes(params)) {
            if (outcome is SearchOutcome.Found) yield(outcome.sample.withSourceSemantics(problem.semantics))
        }
    }

    override fun openEnumerate(params: BacktrackParams): SearchStream<Sample> {
        var traversal: CpSatisfactionTraversal? = null
        val window = ArrayDeque<Sample>()
        return PullSearchStream(
            pull = {
                val cursor = traversal ?: CpSatisfactionTraversal(problem, params, null, lpSolveContext)
                    .also { traversal = it }
                var accepted: Sample? = null
                var ended = false
                while (accepted == null && !ended) {
                    when (val outcome = cursor.next()) {
                        is SearchOutcome.Found -> if (farEnough(outcome.sample, window, params.minHammingDistance)) {
                            accepted = outcome.sample
                            if (params.recentWindow > 0) {
                                if (window.size >= params.recentWindow) window.removeFirst()
                                window.addLast(outcome.sample)
                            }
                        }
                        else -> ended = true
                    }
                }
                accepted?.withSourceSemantics(problem.semantics)
            },
            release = {
                val cursor = traversal
                traversal = null
                window.clear()
                cursor?.close()
            },
        )
    }

    override fun openImprovements(objective: LinearObjective, params: BacktrackParams): SearchStream<MinimizeResult> {
        var search: ResumableMinimize? = null
        var finished = false
        return PullSearchStream(
            pull = {
                val cursor = search ?: ResumableMinimize(this, objective, params, pausable = false).also { search = it }
                when (val event = cursor.runUntilEvent()) {
                    is StepEvent.Incumbent -> {
                        cursor.releaseForSequenceYield()
                        event.result
                    }
                    is StepEvent.Terminal -> {
                        finished = true
                        event.result
                    }
                    StepEvent.Paused -> null
                }
            },
            release = {
                val cursor = search
                search = null
                cursor?.close()
            },
            terminal = { finished },
        )
    }

    /** As the [LinearObjective] overload, for an [objective] known by its score; see [minimize]. */
    fun openImprovements(objective: Objective, params: BacktrackParams): SearchStream<MinimizeResult> {
        if (objective is LinearObjective) return openImprovements(objective, params)
        var search: ResumableScoredMinimize? = null
        var finished = false
        return PullSearchStream(
            pull = {
                val cursor = search
                    ?: ResumableScoredMinimize(this, objective, params, pausable = false).also { search = it }
                when (val event = cursor.runUntilEvent()) {
                    is StepEvent.Incumbent -> event.result
                    is StepEvent.Terminal -> {
                        finished = true
                        event.result
                    }
                    StepEvent.Paused -> null
                }
            },
            release = {
                val cursor = search
                search = null
                cursor?.close()
            },
            terminal = { finished },
        )
    }

    // Keeps the terminal search outcome for finite orchestration.
    internal fun enumerationOutcomes(params: BacktrackParams): SearchStream<SearchOutcome> {
        var traversal: CpSatisfactionTraversal? = null
        val window = ArrayDeque<Sample>()
        return PullSearchStream(
            pull = {
                val cursor = traversal ?: CpSatisfactionTraversal(problem, params, null, lpSolveContext)
                    .also { traversal = it }
                var outcome = checkNotNull(cursor.next())
                while (outcome is SearchOutcome.Found &&
                    !farEnough(outcome.sample, window, params.minHammingDistance)
                ) {
                    outcome = checkNotNull(cursor.next())
                }
                if (outcome is SearchOutcome.Found && params.recentWindow > 0) {
                    if (window.size >= params.recentWindow) window.removeFirst()
                    window.addLast(outcome.sample)
                }
                outcome
            },
            release = {
                val cursor = traversal
                traversal = null
                window.clear()
                cursor?.close()
            },
            terminal = { it !is SearchOutcome.Found },
        )
    }

    /** Branch-and-bound minimization; the last result of [improvements]. */
    override fun minimize(objective: LinearObjective, params: BacktrackParams): MinimizeResult =
        improvements(objective, params).last()

    /**
     * Lowest-scoring assignment [objective] admits, over an [objective] known only by its score; the last result
     * of [improvements]. The search decides every discrete variable, scores each feasible assignment it completes
     * and reports [MinimizeResult.Optimal] once it has covered the space. A
     * [com.eignex.klause.solver.objective.ScopedObjective] lets one assignment stand for every other that agrees on
     * its support, and a [com.eignex.klause.solver.objective.BoundedObjective] prunes against the incumbent.
     *
     * Real variables take one feasible completion per discrete assignment, so a score that may read them ends
     * [MinimizeResult.BestFound]. A space whose feasible points are all rejected ends [MinimizeResult.Unknown]
     * with [TerminationReason.SolutionsRejected]. A [LinearObjective] takes the linear search.
     */
    fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult =
        improvements(objective, params).last()

    /** As the [LinearObjective] overload, for an [objective] known by its score; see [minimize]. */
    fun improvements(objective: Objective, params: BacktrackParams): Sequence<MinimizeResult> =
        if (objective is LinearObjective) {
            improvements(objective, params)
        } else {
            sequence { for (result in openImprovements(objective, params)) yield(result) }
        }

    /**
     * Anytime variant of [minimize]: yields one [MinimizeResult.BestFound] per new incumbent, followed by exactly
     * one terminal verdict ([MinimizeResult.Optimal] / [MinimizeResult.Infeasible] / final
     * [MinimizeResult.BestFound] / [MinimizeResult.Unknown]).
     *
     * With [BacktrackParams.lpConfig], [LpAutoConfig.resolve] enables the LP techniques its emphasis permits whose
     * target structure the problem contains.
     */
    @Suppress("TooGenericExceptionCaught") // a lazy callback failure remains primary if cleanup also fails
    override fun improvements(objective: LinearObjective, params: BacktrackParams): Sequence<MinimizeResult> =
        sequence {
            // `pausable = false` makes a fired cancellation terminal, as a one-shot stream requires.
            val search = ResumableMinimize(this@BacktrackSolver, objective, params, pausable = false)
            try {
                while (true) {
                    when (val event = search.runUntilEvent()) {
                        is StepEvent.Incumbent -> {
                            search.releaseForSequenceYield()
                            yield(event.result.withSourceSemantics(problem.semantics))
                        }

                        is StepEvent.Terminal -> {
                            yield(event.result.withSourceSemantics(problem.semantics))
                            break
                        }

                        StepEvent.Paused -> break // unreachable when pausable = false
                    }
                }
            } catch (failure: Throwable) {
                try {
                    search.close()
                } catch (closeFailure: Throwable) {
                    failure.addSuppressed(closeFailure)
                }
                throw failure
            }
        }
}

// Ceiling on the adaptive cancellation cadence (nodes between deadline polls); slow instances adapt below it.
internal const val CANCEL_CHECK_INTERVAL: Int = 256

// Target wall-clock gap (ms) between deadline polls, so deadline overshoot stays about this small whatever the
// per-node cost.
internal const val CANCEL_CHECK_TARGET_MS: Long = 5

// Defensive cap on cascading backjumps within one search step; a well-formed analyzer terminates well before it.
internal const val MAX_CASCADING_BACKJUMPS: Int = 64

// After this many identical re-derivations of one clause, its conflicts are handled chronologically: the
// backjump-and-assert cycle is not progressing. Healthy re-learning after forgetting or restarts never trips it.
internal const val RELEARN_FALLBACK_THRESHOLD: Int = 8
