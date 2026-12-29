package com.eignex.klause.solver.execution

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.followStopControl
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.toLongExact

// Completes the points its arm finds, one after the other, with a complete search of the problem the portfolio decides,
// in which the columns the point gives are pinned. So a completed point is a model the engine itself checked.
internal class PinnedSearchCompletion(
    private val cancellation: ExecutionControl,
    // Work the searches spend that their own meters leave out, in the same units.
    private val unmetered: () -> Long = { 0L },
    // Opens the search, which pauses once its slice fires, or answers null where the problem holds no column of the
    // point. Without a pin the search would only repeat one of the portfolio's own arms.
    private val open: (point: SourcePoint, slice: ExecutionControl) -> ResumableSolve?,
) : SourcePointCompletion {
    private var searched: SourcePoint? = null
    private var search: ResumableSolve? = null
    private var retiredWork = 0L
    private var current: ExecutionControl = ExecutionControl.Never

    override val work: Long
        get() = saturatedAdd(saturatedAdd(retiredWork, search?.work ?: 0L), unmetered())

    override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion {
        current = stop
        if (searched !== point) {
            search?.let(::retire)
            searched = point
        }
        val running = search ?: open(point, followStopControl { current })?.also { search = it }
            ?: return SourceCompletion.Withheld
        val result = try {
            running.runSlice(cancellation, Long.MAX_VALUE, -1L)
        } catch (_: SearchInitializationCancelled) {
            retire(running)
            return SourceCompletion.Stopped
        }
        return when (result) {
            is SolveResult.Sat -> SourceCompletion.Completed(result.assignment)
            is SolveResult.Unsat -> SourceCompletion.Withheld
            is SolveResult.Unknown -> if (stop()) {
                retire(running)
                SourceCompletion.Stopped
            } else {
                SourceCompletion.Withheld
            }
            null -> SourceCompletion.Stopped
        }
    }

    // A search the slice ended for good has released its state, so the next attempt builds another.
    private fun retire(finished: ResumableSolve) {
        finished.close()
        retiredWork = saturatedAdd(retiredWork, finished.work)
        search = null
    }

    override fun close() {
        search?.close()
    }
}

// The pins this point gives in [problem]. Presolve may have settled a column otherwise than the point did, as a fixing
// by dominance does. Such a column keeps the value of the problem. Real columns are left to the caller.
internal fun SourcePoint.finitePins(problem: BakedProblem): Assumptions {
    val root = problem.rootDeductions as? PropagationResult.Implied ?: return Assumptions.None
    val bools = this.bools.filter { (id, value) -> (root.boolValueOrNull(id) ?: value) == value }
    val ints = HashMap<Int, Long>(this.ints.size)
    for ((id, value) in this.ints) {
        if (!value.fitsLong()) continue
        val pinned = value.toLongExact()
        if (pinned in problem.rootIntDomain(id)) ints[id] = pinned
    }
    return Assumptions(bools, ints)
}
