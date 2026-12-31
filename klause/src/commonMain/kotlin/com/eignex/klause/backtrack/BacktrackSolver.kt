package com.eignex.klause.backtrack

import com.eignex.klause.count.AnytimeCounter
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.ApproxMC
import com.eignex.klause.count.Count
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.accurateSamples
import com.eignex.klause.count.scopedApproximateCount
import com.eignex.klause.count.scopedExactCount
import com.eignex.klause.count.withEffectiveCancellation
import com.eignex.klause.engine.NumberedOptimization
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.PullSearchStream
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.RepairSearchStep
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.Solver
import com.eignex.klause.engine.asSearchStream
import com.eignex.klause.engine.inSourceOrder
import com.eignex.klause.engine.terminationReason
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.search.SharedRootLpPoint
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.withLifetime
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
    private val nativeProjection: PropagationProblem? = null,
    internal val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    internal val relaxation: BacktrackRelaxationProvider? = null,
) : Solver<BacktrackParams>,
    Optimizer<BacktrackParams>,
    ResumableOptimizer<BacktrackParams>,
    ResumableSolver<BacktrackParams> {

    /** Solve a baked discrete problem with finite-domain propagation and backtracking. */
    constructor(problem: BakedProblem) : this(problem, nativeProjection = null)

    internal fun withTuning(tuning: BacktrackTuning): BacktrackSolver {
        if (tuning == this.tuning) return this
        return BacktrackSolver(problem, nativeProjection, tuning, relaxation).also {
            it.sharedPropagationIndexes = sharedPropagationIndexes
            it.sharedRootLpPoint = sharedRootLpPoint
        }
    }

    internal fun forProblem(target: BakedProblem): BacktrackSolver =
        BacktrackSolver(target, tuning = tuning, relaxation = relaxation)

    internal fun propagationProjection(nativeSat: Boolean, model: BakedProblem = problem): PropagationProblem =
        if (nativeSat && nativeProjection?.isNativeSatEligible == true && nativeProjection.problem === model) {
            nativeProjection
        } else {
            PropagationProblem(model)
        }

    internal var sharedPropagationIndexes: SharedPropagationIndexes? = null
    internal var sharedRootLpPoint: SharedRootLpPoint? = null

    private fun compactSolver(root: BakedProblem = problem.compactRoot): BacktrackSolver =
        forProblem(root)

    /** Open a stateful session retaining root-valid learned clauses, branching activities, and LP basis state. */
    override fun session(): BacktrackSession = BacktrackSession(this)

    private fun BacktrackParams.forQuery(query: NumberedOptimization): BacktrackParams = copy(
        assumptions = query.scope.compact,
        improvedSolutionSink = improvedSolutionSink?.let { sink ->
            { point, score -> sink(query.scope.lift(point), score) }
        },
        toleranceCheck = toleranceCheck?.let { check -> { point -> check(query.scope.lift(point)) } },
    )

    /** Solve once and return a [SolveResult]. */
    fun solve(): SolveResult = solve(BacktrackParams())

    /** Draw a single diverse sample, or null if none exists. */
    fun sample(): SampleResult = sample(BacktrackParams())

    /** Lazily draw diverse samples. */
    fun samples(): Sequence<Sample> = samples(BacktrackParams())

    /** Lazily enumerate distinct models. */
    fun enumerate(): Sequence<Sample> = enumerate(BacktrackParams())

    /** Optimise against [objective] under the hard constraints. */
    fun minimize(objective: Objective): MinimizeResult = minimize(objective, BacktrackParams())

    override fun approximateCount(config: ApproxCountConfig): Count =
        if (problem.sourceLayout == null) ApproxMC.run(problem, config, relaxation)
        else problem.scopedApproximateCount(Assumptions.None, config, relaxation)

    override fun exactCount(config: ExactCountConfig): Sequence<Count> =
        if (problem.sourceLayout == null) AnytimeCounter.run(problem, config, relaxation)
        else problem.scopedExactCount(Assumptions.None, config, relaxation)

    override fun samples(config: SamplingConfig, params: BacktrackParams): Sequence<Sample> = when (config.quality) {
        SampleQuality.CHEAP -> samples(params)
        SampleQuality.ACCURATE -> problem.accurateSamples(
            params.assumptions,
            config.withEffectiveCancellation(params.cancellation),
            relaxation ?: params.relaxation?.runtimeHandle()?.provider,
        )
    }

    /**
     * Open an explicit-state, pausable branch-and-bound over [objective]. See [ResumableSearch].
     * [BacktrackParams.cancellation] bounds construction, while a separately bound lifetime token persists.
     */
    override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch = when {
        problem.sourceLayout != null -> {
            val query = NumberedOptimization(problem, objective, params.assumptions, params.cancellation)
            compactSolver(query.problem).resumable(query.score, params.forQuery(query))
                .inSourceOrder(query.scope)
        }
        objective !is LinearObjective -> ResumableScoredMinimize(this, objective, params)
        hasAtomicOptimizationOpening(params) -> ResumableMinimize(this, objective, params)
        else -> PreparingMinimize(this, objective, params)
    }

    internal fun hasAtomicOptimizationOpening(params: BacktrackParams): Boolean =
        (params.nativeSat ?: true) && params.componentFactory == null && propagationProjection(true).isNativeSatEligible

    // One persistent ResumableMinimize, rebound per LNS fragment above a stable root, so its learned clauses,
    // integer rows and LP relaxation survive across fragments. The fragment cutoff replaces params'
    // objectiveBoundSupplier.
    @Suppress("TooGenericExceptionCaught") // the repair owner must preserve arbitrary primary and cleanup failures
    internal fun openRepair(
        objective: LinearObjective,
        params: BacktrackParams,
        deferredPreparation: Boolean = false,
        ownsWorkDebt: Boolean = !deferredPreparation,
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
            ownsWorkDebt = ownsWorkDebt,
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
                    failure.suppressing { handle.close() }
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

    override fun describe(params: BacktrackParams): String {
        val lp = params.relaxation?.describe() ?: "off"
        return """
            backtrack
              seed:        ${params.randomSeed ?: "auto"}
              var-select:  ${params.variableSelector::class.simpleName}
              val-select:  ${params.valueSelector::class.simpleName}
              luby:        ${params.lubyRestartBase ?: "off"}
              max-learned: ${params.maxLearnedClauses ?: "unbounded"}
              lp:          $lp
        """.trimIndent()
    }

    override fun solve(params: BacktrackParams): SolveResult {
        problem.sourceLayout?.let {
            val scope = NumberedBooleanScope(it, params.assumptions)
            return compactSolver().solve(params.copy(assumptions = scope.compact)).inSourceOrder(scope)
        }
        val sink = SolveStatsSink(backend = "backtrack")
        sink.start()
        return CpSatisfactionTraversal(
            problem, params, sink, relaxation, singleModel = true, tuning = tuning,
        ).use { traversal ->
            val outcome = checkNotNull(traversal.next()) { "an unsliced traversal never pauses" }
            verdictOf(outcome, params.assumptions, sink)
        }
    }

    /** Open a satisfaction search that pauses and resumes across slices. See [ResumableSolve]. */
    override fun resumableSolve(params: BacktrackParams): ResumableSolve {
        val layout = problem.sourceLayout ?: return ResumableSatisfaction(this, params)
        val scope = NumberedBooleanScope(layout, params.assumptions)
        return compactSolver().resumableSolve(params.copy(assumptions = scope.compact)).inSourceOrder(scope)
    }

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
        problem.sourceLayout?.let {
            val scope = NumberedBooleanScope(it, params.assumptions)
            val gaps = Random(seed)
            yieldAll(compactSolver().samples(params.copy(assumptions = scope.compact)).map {
                scope.draw(it, gaps.nextLong())
            })
            return@sequence
        }
        while (true) {
            val outcome = CpSatisfactionTraversal(
                problem, params.copy(randomSeed = seed), null, relaxation, tuning = tuning,
            ).use { traversal -> checkNotNull(traversal.next()) { "an unsliced traversal never pauses" } }
            if (outcome !is SearchOutcome.Found) return@sequence
            yield(outcome.sample.withSourceSemantics(problem.semantics))
            // Deterministic LCG advance: the same parent seed reproduces the same sample sequence.
            seed = seed * 6364136223846793005L + 1442695040888963407L
        }
    }

    /**
     * Distinct models from one depth-first traversal. Given enough budget, every feasible assignment is yielded
     * exactly once; the optional rolling Hamming-distance window adds spacing between yields.
     */
    override fun enumerate(params: BacktrackParams): Sequence<Sample> = sequence {
        for (sample in openEnumerate(params)) yield(sample)
    }

    override fun openEnumerate(params: BacktrackParams): SearchStream<Sample> {
        problem.sourceLayout?.let { layout ->
            val scope = NumberedBooleanScope(layout, params.assumptions)
            val active = compactSolver().openEnumerate(
                params.copy(assumptions = scope.compact, minHammingDistance = 0, recentWindow = 0),
            )
            val recent = ArrayDeque<Sample>()
            return active.flatMap { scope.enumerate(it, params.cancellation) }.filter { sample ->
                val accepted = farEnough(sample, recent, params.minHammingDistance)
                if (accepted && params.recentWindow > 0) {
                    if (recent.size >= params.recentWindow) recent.removeFirst()
                    recent.addLast(sample)
                }
                accepted
            }.asSearchStream(release = active::close)
        }
        val outcomes = enumerationOutcomes(params)
        return PullSearchStream(
            pull = { (outcomes.next() as? SearchOutcome.Found)?.sample?.withSourceSemantics(problem.semantics) },
            release = outcomes::close,
        )
    }

    override fun openImprovements(objective: Objective, params: BacktrackParams): SearchStream<MinimizeResult> {
        if (problem.sourceLayout != null) {
            val query = NumberedOptimization(problem, objective, params.assumptions, params.cancellation)
            return compactSolver(query.problem)
                .openImprovements(query.score, params.forQuery(query))
                .inSourceOrder(query.scope)
        }
        return if (objective is LinearObjective) {
            openImprovementStream(
                open = { ResumableMinimize(this, objective, params, pausable = false) },
                advance = ResumableMinimize::runUntilEvent,
                onIncumbent = ResumableMinimize::releaseForSequenceYield,
            )
        } else {
            openImprovementStream(
                open = { ResumableScoredMinimize(this, objective, params, pausable = false) },
                advance = ResumableScoredMinimize::runUntilEvent,
            )
        }
    }

    // `pausable = false` makes a fired cancellation terminal, as a one-shot stream requires.
    private fun <S : AutoCloseable> openImprovementStream(
        open: () -> S,
        advance: (S) -> StepEvent,
        onIncumbent: (S) -> Unit = {},
    ): SearchStream<MinimizeResult> {
        var search: S? = null
        var finished = false
        return PullSearchStream(
            pull = {
                val cursor = search ?: open().also { search = it }
                when (val event = advance(cursor)) {
                    is StepEvent.Incumbent -> {
                        onIncumbent(cursor)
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

    // Keeps the terminal search outcome for finite orchestration.
    internal fun enumerationOutcomes(params: BacktrackParams): SearchStream<SearchOutcome> {
        var traversal: CpSatisfactionTraversal? = null
        val window = ArrayDeque<Sample>()
        return PullSearchStream(
            pull = {
                val cursor = traversal
                    ?: CpSatisfactionTraversal(
                        problem, params, null, relaxation, tuning = tuning,
                    ).also { traversal = it }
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

    /**
     * Branch-and-bound minimization; the last result of [improvements].
     *
     * An [objective] other than a [LinearObjective] is known only by its score, and the result is the lowest-scoring
     * assignment it admits. The search decides every discrete variable, scores each feasible assignment it completes
     * and reports [MinimizeResult.Optimal] once it has covered the space. A
     * [com.eignex.klause.solver.objective.ScopedObjective] lets one assignment stand for every other that agrees on
     * its support, and a [com.eignex.klause.solver.objective.BoundedObjective] prunes against the incumbent.
     *
     * Real variables take one feasible completion per discrete assignment, so a score that may read them ends
     * [MinimizeResult.BestFound]. A space whose feasible points are all rejected ends [MinimizeResult.Unknown]
     * with [TerminationReason.SolutionsRejected].
     */
    override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult =
        improvements(objective, params).last()

    /**
     * Anytime variant of [minimize]: yields one [MinimizeResult.BestFound] per new incumbent, followed by exactly
     * one terminal verdict ([MinimizeResult.Optimal] / [MinimizeResult.Infeasible] / final
     * [MinimizeResult.BestFound] / [MinimizeResult.Unknown]).
     *
     * With [BacktrackParams.relaxation], the configured relaxation module supplies bounding, cuts,
     * and primal guidance alongside finite-domain search.
     */
    override fun improvements(objective: Objective, params: BacktrackParams): Sequence<MinimizeResult> =
        sequence { for (result in openImprovements(objective, params)) yield(result) }

    /** Receiver of the `source` factories, which select this engine for an original model. */
    companion object
}
