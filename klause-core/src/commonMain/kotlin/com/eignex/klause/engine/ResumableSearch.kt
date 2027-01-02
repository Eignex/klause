package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException
import kotlin.time.Duration.Companion.milliseconds

/**
 * What every pause/resume handle reports about its search, whichever question the search answers. A handle is
 * single-threaded and stateful. Closing is idempotent: a closed pending handle rejects slices, while a terminal
 * verdict remains readable.
 */
interface ResumableHandle : AutoCloseable {
    /** True once a slice has returned a terminal verdict; further slices return it without doing work. */
    val isDone: Boolean

    /**
     * Counters accumulated so far, whether or not the search has finished. Cumulative for this handle, so fold
     * each handle once rather than per slice. Readable after [close], including counters finalized while closing.
     */
    val stats: SolveStats

    /**
     * Work spent so far, in the units a slice's node allowance budgets: one per search node, plus LP work at the
     * rate the search charges it per node, and propagation work at its measured rate. Cumulative for this handle.
     */
    val work: Long get() = stats.search.nodes.sum.toLong()

    /** Work performed while opening this handle, included in [work]. */
    val initialWork: Long get() = 0L

    /** When true, another slice can continue private initialization before searching. */
    val preparationPending: Boolean get() = false

    override fun close() {}
}

// A handle that can also be driven by an allowance of scheduling instructions.
@InternalKlauseApi
interface InstructionSliced : ResumableHandle {
    // Cumulative scheduling instructions; LNS allowances can differ from observed inner-engine work.
    val chargedInstructions: Long get() = stats.ls.moves.sum.toLong()

    // Work outside the charged instructions. Its balance can fall when a later offer repays an earlier overrun.
    val auxiliaryWork: Long get() = 0L
}

/**
 * A pause/resume handle over an optimisation. Each [runSlice] advances the retained search state
 * (incumbent, heuristics, engine state) and returns at a checkpoint the next slice continues from.
 * Obtain one from a [ResumableOptimizer].
 */
interface ResumableSearch : ResumableHandle {
    /**
     * Advance the search for up to [sliceMillis] more milliseconds, until [global] fires, or until it
     * completes. Each strictly improving incumbent is passed to [onIncumbent] as it lands.
     *
     * Returns the terminal verdict if the search completed during this slice, otherwise `null`. A search
     * exhausted under an external bound reports [MinimizeResult.BestFound] or [MinimizeResult.Unknown] with
     * [TerminationReason.SearchExhausted]. After a verdict, [isDone] is `true` and further calls return it.
     *
     * A non-negative [sliceNodes] also ends the slice after that many search nodes, if that comes before
     * [sliceMillis]. A node budget makes the pause point reproducible; pass [Long.MAX_VALUE] for [sliceMillis] to
     * rely on it alone. ExecutionControl is cooperative, so atomic engine work can overrun a slice.
     */
    fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long = -1L,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult?
}

// What one slice may spend. A handle reads the limits it counts: null instructions follow from the nodes, and a null
// exchange rate is the handle's own.
@InternalKlauseApi
class SliceAllowance(
    val global: ExecutionControl,
    val millis: Long,
    val nodes: Long = -1L,
    val instructions: Long? = null,
    val instructionsPerWork: Double? = null,
    val pause: Cancellation = Cancellation.Never,
) {
    // The limit of a handle that counts one unit for nodes and instructions alike.
    val units: Long get() = (instructions ?: nodes).let { if (it < 0L) Long.MAX_VALUE else it }

    // Fires when the slice has used its time, which starts here.
    fun deadline(): ExecutionControl =
        if (millis == Long.MAX_VALUE) ExecutionControl.Never else ExecutionControl.after(millis.milliseconds)
}

@InternalKlauseApi
interface AllowanceSearch : ResumableSearch {
    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = runSlice(SliceAllowance(global, sliceMillis, sliceNodes), onIncumbent)

    fun runSlice(allowance: SliceAllowance, onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult?
}

// A search that takes no allowance keeps its millisecond and node limits.
@InternalKlauseApi
fun ResumableSearch.runWithin(
    allowance: SliceAllowance,
    onIncumbent: (MinimizeResult.WithSample) -> Unit,
): MinimizeResult? = if (this is AllowanceSearch) runSlice(allowance, onIncumbent)
else runSlice(allowance.global, allowance.millis, allowance.nodes, onIncumbent)

// Honours a pause, which ends the current slice while preserving traversal and unfinished completions.
@InternalKlauseApi
interface SlicePausableSearch : AllowanceSearch

@InternalKlauseApi
interface ReseedGuard {
    val canReseed: Boolean
    val canContinuePreparation: Boolean get() = false
}

// A complete minimization that may prune against an optimality-gap cutoff below its incumbent. gapFloor is the least
// proved bound a gap prune supplied (positive infinity otherwise): unseen points and shared facts hold only below it.
// exhaustionBound is what exhaustion proved, negative infinity until exhausted, and NaN
// for a wrapped search that reports none, whose exhaustion proves the cutoff it read.
@InternalKlauseApi
interface GapBoundedSearch {
    val appliedOptimalityGap: Boolean
    val gapFloor: Double
    val exhaustionBound: Double
}

@InternalKlauseApi
interface SliceWorkAccounting {
    val repaidWork: Long?
}

@InternalKlauseApi
interface SlicePreparation {
    // True when the most recent slice spent its whole turn in preparation without entering search.
    val slicePreparationOnly: Boolean
}

/**
 * An [Optimizer] whose search state can be paused and resumed across slices, such as
 * `BacktrackSolver` and `LocalSearchSolver`.
 */
interface ResumableOptimizer<P : SolverParams> : Optimizer<P> {
    /** Open a fresh [ResumableSearch] minimising [objective] under [params]. The invocation token
     *  bounds construction. Tokens bound with [SolverParams.withLifetimeCancellation] persist through
     *  every [ResumableSearch.runSlice], composing with its `global` token and slice allowance. */
    fun resumable(objective: Objective, params: P): ResumableSearch
}

/**
 * A pause/resume handle over a satisfaction search: the [ResumableSearch] of a model with no objective. The
 * learned clauses, trail and heuristics persist across [runSlice] calls, so an arm scheduled in segments continues
 * its search rather than starting it over. Obtain one from a [ResumableSolver].
 */
interface ResumableSolve : ResumableHandle {
    /**
     * Advance the search until it reaches a verdict, [global] fires, or the slice ends: after [sliceNodes]
     * work units when non-negative, or after [sliceMillis] of wall time, whichever comes first. Returns the
     * verdict once the search has one, else null with the search paused for the next call. After a verdict,
     * [isDone] is true and further calls return that verdict without doing work.
     */
    fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult?
}

@InternalKlauseApi
interface InstructionSlicedSolve : ResumableSolve, InstructionSliced {
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        runSlice(SliceAllowance(global, sliceMillis, sliceNodes))

    fun runSlice(allowance: SliceAllowance): SolveResult?
}

@InternalKlauseApi
interface IncumbentBootstrapSearch : ResumableSearch {
    val bootstrapPending: Boolean
}

@InternalKlauseApi
interface InstructionSlicedSearch : AllowanceSearch, InstructionSliced

// Offers `units` as instructions when they are counted so and the search counts them, and as nodes otherwise.
@InternalKlauseApi
fun ResumableSearch.runUnits(
    global: ExecutionControl,
    millis: Long,
    units: Long,
    asInstructions: Boolean,
    onIncumbent: (MinimizeResult.WithSample) -> Unit,
): MinimizeResult? = if (asInstructions && this is InstructionSlicedSearch) {
    runSlice(SliceAllowance(global, millis, instructions = units), onIncumbent)
} else {
    runSlice(global, millis, units, onIncumbent)
}

/** A [Solver] that can hand out a [ResumableSolve], such as `BacktrackSolver` and `LocalSearchSolver`. */
interface ResumableSolver<P : SolverParams> : Solver<P> {
    /** Open a fresh [ResumableSolve] under [params]; their cancellation bounds construction and is superseded
     *  per slice. */
    fun resumableSolve(params: P): ResumableSolve
}

// One persistent search for the LNS repair loop: learned clauses and the LP warm start carry across fragments.
@InternalKlauseApi
interface RepairSearch : AutoCloseable {
    val stats: SolveStats get() = SolveStats.EMPTY
    val work: Long get() = stats.search.nodes.sum.toLong()
    fun prepare(cancellation: ExecutionControl, work: Long): Boolean = true

    fun begin(assumptions: Assumptions, decisionBudget: Long, cutoff: Double, cancellation: ExecutionControl)

    fun beginExact(assumptions: Assumptions, decisionBudget: Long, cutoff: BigFraction,
        cancellation: ExecutionControl, work: Long = -1L): Boolean =
        throw UnsupportedOperationException("exact repair cutoffs are unavailable")

    fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long): RepairSearchStep

    // The cutoff must be non-increasing across calls: the reused session keeps permanent objective-bound
    // clauses, which stay sound only while every stale bound is looser than the current one.
    fun repair(assumptions: Assumptions, decisionBudget: Long, cutoff: Double,
        cancellation: ExecutionControl): Sample? = repairStep(assumptions, decisionBudget, cutoff, cancellation).sample

    fun repairStep(
        assumptions: Assumptions,
        decisionBudget: Long,
        cutoff: Double,
        cancellation: ExecutionControl,
        workBudget: Long = -1L,
    ): RepairSearchStep {
        if (workBudget >= 0L) {
            return runBoundedRepairStep(this, assumptions, decisionBudget, cutoff, cancellation, workBudget)
        }
        begin(assumptions, decisionBudget, cutoff, cancellation)
        while (true) {
            val step = runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
            if (step.reason != null) return step
        }
    }

    override fun close() {}
}

private fun runBoundedRepairStep(
    search: RepairSearch,
    assumptions: Assumptions,
    decisionBudget: Long,
    cutoff: Double,
    cancellation: ExecutionControl,
    workBudget: Long,
): RepairSearchStep {
    if (workBudget == 0L) {
        val reason = if (cancellation()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted
        return RepairSearchStep(null, reason)
    }
    val workBefore = search.work
    var workExhausted = false
    val control = cancellation or ExecutionControl {
        ((search.work - workBefore).coerceAtLeast(0L) >= workBudget).also { if (it) workExhausted = true }
    }
    search.begin(assumptions, decisionBudget, cutoff, control)
    val remaining = (workBudget - (search.work - workBefore).coerceAtLeast(0L)).coerceAtLeast(0L)
    if (remaining == 0L || control()) {
        val reason = if (cancellation()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted
        return RepairSearchStep(null, reason)
    }
    val step = search.runSlice(control, Long.MAX_VALUE, remaining)
    val reason = when {
        step.reason == null -> TerminationReason.BudgetExhausted
        step.reason == TerminationReason.Cancelled && workExhausted && !cancellation() ->
            TerminationReason.BudgetExhausted
        else -> step.reason
    }
    return if (reason == step.reason) step else step.copy(reason = reason)
}

@InternalKlauseApi
data class RepairSearchStep(val sample: Sample?, val reason: TerminationReason?)

@InternalKlauseApi
class SearchInitializationCancelled(val stats: SolveStats, val work: Long) :
    CancellationException("search initialization cancelled")
