package com.eignex.klause.backtrack

import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.lifetimeCancellation
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.terminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.followStopControl
import com.eignex.klause.util.workScheduled

// Minimization of a caller-scored objective: a satisfaction traversal that decides every column, scores each model it
// completes and proves an optimum by covering the space. ScoredModelRules holds the incumbent and what the search may
// exclude; this driver owns the slices, as ResumableMinimize does for a linear objective, and the verdict.
@Suppress("TooGenericExceptionCaught") // ownership boundaries preserve arbitrary primary and cleanup failures
internal class ResumableScoredMinimize(
    solver: BacktrackSolver,
    objective: Objective,
    params0: BacktrackParams,
    // true: a fired cancellation is a slice boundary runSlice may resume past; false: a hard terminal stop.
    private val pausable: Boolean = true,
) : SlicePausableSearch, SliceWorkAccounting, GapBoundedSearch {
    private val problem = solver.problem

    init {
        val source = problem.semantics.effective
        val envelopeGap = problem.semantics.usesFeasibilityEnvelope && source.optimalityTolerance?.isExact == false
        require(params0.optimalityGap == null || (source.optimalityTolerance?.isExact != true &&
            (source.feasibilityTolerance?.isExact != true || envelopeGap))) {
            "an exact source closes its objective bound exactly"
        }
    }

    private val lifetimeToken = params0.cancellation.lifetimeCancellation()
    private var globalToken: ExecutionControl = params0.cancellation
    private var slicePause: Cancellation = Cancellation.Never
    private val sink = SolveStatsSink(backend = "backtrack").also { it.start() }

    // Its LP and propagation readings wait for the traversal below; nothing arms the slice before the first runSlice.
    private val slice: SliceBudget = SliceBudget(
        { sink.search.searchWork },
        { traversal.lpWork() },
        { traversal.propagationWork() },
    )
    private val params = if (!pausable) params0 else params0.copy(
        cancellation = cancelledWhen(
            { listOfNotNull(globalToken.deadline(), slice.deadline).minOrNull() },
            { globalToken.workScheduled() },
            { globalToken.stopPolling },
        ) { globalToken() || slice.expired() || slicePause.isCancelled() },
    )
    private val rules = ScoredModelRules(problem, objective, params)
    private val traversal: CpSatisfactionTraversal = CpSatisfactionTraversal(
        problem,
        params,
        sink,
        solver.lpSolveContext,
        propagationCancellation = followStopControl { globalToken },
        projection = solver.propagationProjection(params.nativeSat ?: true),
        deferredInitialization = pausable,
        slice = if (!pausable) null else TraversalSlice(pauses = { true }, beforeBranch = {
            slice.charge()
            slice.workExpired() || slicePause.isCancelled()
        }, remainingLpWork = slice::remainingLpWork),
        scored = rules,
    )

    private val externalShared = params.objectiveBoundSupplier != null || params.sharedIncumbents != null
    private var done: MinimizeResult? = null
    private var closed = false

    override val isDone: Boolean get() = done != null
    override val preparationPending: Boolean get() = !closed && traversal.preparationPending
    override val stats: SolveStats get() = sink.snapshot()
    override val work: Long get() = slice.spent()
    override var repaidWork: Long = 0L
        private set
    override val appliedOptimalityGap: Boolean get() = rules.appliedOptimalityGap
    override val gapFloor: Double get() = rules.gapFloor
    override var exhaustionBound = Double.NEGATIVE_INFINITY
        private set
    override val initialWork: Long = slice.spent()

    init {
        if (pausable && (globalToken() || traversal.initializationCancelled)) {
            val cancelled = SearchInitializationCancelled(stats, work)
            closeAfter(cancelled)
            throw cancelled
        }
    }

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        repaidWork = 0L
        done?.let { return it }
        check(!closed) { "search is closed" }
        if (pause.isCancelled()) return null
        globalToken = (lifetimeToken or global).bindStopControl()
        if (!traversal.hasRootOutcome) {
            val admitted = slice.begin(sliceMillis, sliceNodes)
            repaidWork = slice.repaidWork
            if (!admitted) return null
        }
        traversal.fixedCancellationCadence = slice.workBounded
        slicePause = pause
        try {
            while (true) {
                when (val event = runUntilEvent()) {
                    is StepEvent.Incumbent -> onIncumbent(event.result)

                    is StepEvent.Terminal -> return event.result

                    StepEvent.Paused -> {
                        slice.noteOverspend()
                        sink.search.observeRootFixed(traversal.rootFixedVariableCount())
                        return null
                    }
                }
            }
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        } finally {
            slicePause = Cancellation.Never
        }
    }

    // Advances to the next incumbent, the terminal verdict or, in pausable mode, the slice boundary.
    fun runUntilEvent(): StepEvent {
        done?.let { return StepEvent.Terminal(it) }
        check(!closed) { "search is closed" }
        try {
            return when (val outcome = traversal.next()) {
                null -> StepEvent.Paused
                is SearchOutcome.Found -> StepEvent.Incumbent(publishIncumbent())
                is SearchOutcome.Exhausted -> terminal(exhausted(outcome))
                is SearchOutcome.BudgetCapped -> terminal(budgetCapped(outcome))
            }
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    private fun publishIncumbent(): MinimizeResult.WithSample {
        val sample = checkNotNull(rules.incumbent)
        val score = rules.incumbentScore
        params.improvedSolutionSink?.invoke(sample, score.value)
        params.onEvent?.invoke(SearchEvent.Incumbent(score.value))
        return MinimizeResult.BestFound(sample, score.value, TerminationReason.BudgetExhausted, sink.snapshot(),
            exactObjective = score.exact)
    }

    private fun terminal(result: MinimizeResult): StepEvent {
        val qualified = result.withSourceSemantics(problem.semantics)
        done = qualified
        close()
        return StepEvent.Terminal(qualified)
    }

    private fun exhausted(outcome: SearchOutcome.Exhausted): MinimizeResult {
        if (outcome.indeterminate || rules.hasOpenLeaf) return unproved(outcome.stopCause.terminationReason())
        val best = rules.incumbent
        val external = rules.externalCutoff()
        if (!external.value.isNaN()) {
            exhaustionBound = minOf(rules.gapFloor, external.lowerValue, rules.incumbentScore.lowerValue)
        }
        // Every model was seen and refused, so the model is feasible all the same.
        if (best == null && rules.sawModel && !rules.readCutoff) return unproved(TerminationReason.SolutionsRejected)
        // A cutoff from outside may have hidden models.
        if (externalShared) return unproved(TerminationReason.SearchExhausted)
        sink.stop()
        val stats = sink.snapshot()
        if (best == null) return MinimizeResult.Infeasible(outcome.core, stats)
        val score = rules.incumbentScore
        val gapBound = when {
            score.exact != null -> rules.exactGapBound()
            exhaustionBound < score.value -> params.optimalityGap?.exhaustedBound(score.value, exhaustionBound)
            else -> null
        }
        return MinimizeResult.Optimal(best, score.value, stats, gapBound = gapBound, exactObjective = score.exact)
    }

    private fun budgetCapped(outcome: SearchOutcome.BudgetCapped): MinimizeResult {
        sink.timedOut = true
        return unproved(outcome.stopCause?.terminationReason() ?: TerminationReason.BudgetExhausted)
    }

    private fun unproved(reason: TerminationReason): MinimizeResult {
        sink.stop()
        val stats = sink.snapshot()
        val best = rules.incumbent ?: return MinimizeResult.Unknown(reason, stats)
        val score = rules.incumbentScore
        return MinimizeResult.BestFound(best, score.value, reason, stats, exactObjective = score.exact)
    }

    override fun close() {
        if (closed) return
        closed = true
        sink.stop()
        traversal.close()
    }

    private fun closeAfter(failure: Throwable) {
        try {
            close()
        } catch (closeFailure: Throwable) {
            if (closeFailure !== failure) failure.addSuppressed(closeFailure)
        }
    }
}
