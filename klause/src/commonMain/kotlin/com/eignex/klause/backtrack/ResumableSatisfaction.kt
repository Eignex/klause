package com.eignex.klause.backtrack

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RetainedBooleanClause
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.SliceControl
import com.eignex.klause.solver.resources.searchWork
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.suppressing

// Satisfaction driver for a single-threaded portfolio: one CpSatisfactionTraversal advanced a slice at a time.
// A slice pauses at decision or LP iteration granularity and keeps learned clauses, trail and heuristics.
//
// Two tokens stop it, as in ResumableMinimize. The run's own token, handed to each runSlice, ends the search;
// root preparation polls that token. Shared decision assertions also poll the slice allowance; an interrupted
// assertion retracts to its completed parent and retries the same alternative on resumption.
@Suppress("TooGenericExceptionCaught") // ownership boundaries preserve arbitrary primary and cleanup failures
internal class ResumableSatisfaction(
    private val solver: BacktrackSolver,
    params0: BacktrackParams,
    ownsWorkDebt: Boolean = true,
    coreProjection: ExecutionControl? = null,
    preparedSession: PropagationSession? = null,
    preparedSeed: PropagationResult? = null,
    private val rebindable: Boolean = false,
    private val containingSlice: ExecutionControl = ExecutionControl.Never,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    onCompletedQuery: ((PropagationSession, Boolean) -> Unit)? = null,
) : ResumableSolve {
    private val sink = SolveStatsSink(backend = "backtrack").also { it.start() }

    // Its LP reading waits for the traversal below; nothing arms the slice before the first runSlice.
    private val slice: SliceBudget = SliceBudget(
        { sink.search.searchWork },
        { traversal.lpWork() },
        { traversal.propagationWork() },
        ownsWorkDebt = ownsWorkDebt,
        theoryWork = if (params0.componentFactory == null) null else SliceBudget.Counter { traversal.componentWork() },
    )
    private val control = SliceControl(params0.cancellation, slice, containingSlice = containingSlice)
    private val params = params0.copy(cancellation = control.sliceEnd)
    private var assumptions = params0.assumptions
    private val traversal: CpSatisfactionTraversal = CpSatisfactionTraversal(
        solver.problem,
        params,
        sink,
        solver.relaxation,
        propagationCancellation = control.runEnd,
        projection = preparedSession?.projection ?: solver.propagationProjection(params.nativeSat ?: true),
        deferredInitialization = true,
        singleModel = true,
        coreProjection = coreProjection,
        preparedSession = preparedSession,
        preparedSeed = preparedSeed,
        rebindable = rebindable,
        retainedRootClauses = retainedRootClauses,
        onCompletedQuery = onCompletedQuery,
        slice = TraversalSlice(pauses = {
            !control.solveCancelled() && control.runEnd.deadline()?.hasPassedNow() != true
        }, beforeBranch = {
            slice.charge()
            slice.workExpired()
        }, remainingLpWork = slice::remainingLpWork),
        tuning = solver.tuning,
    )

    private var done: SolveResult? = null
    private var rebindPending = false
    private var closed = false

    override val isDone: Boolean get() = done != null
    override val preparationPending: Boolean get() = traversal.preparationPending

    override val stats: SolveStats get() = sink.snapshot()

    override val work: Long get() = slice.spent()

    internal val propagationWork: Long get() = traversal.propagationWork()

    override val initialWork: Long = slice.spent()

    init {
        try {
            if (control.solveCancelled() || traversal.initializationCancelled) {
                throw SearchInitializationCancelled(stats, work)
            }
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    internal fun splitLiteral(): Int? = traversal.splitLiteral()

    internal fun retainPartition(literal: Int): Boolean {
        check(rebindable && !closed && done == null)
        val restricted = Assumptions(bools = assumptions.bools +
            (Lit.variable(literal) to Lit.isPositive(literal)))
        if (!traversal.retainPartition(literal)) return false
        assumptions = restricted
        return true
    }

    internal val canAddIncrementalClauses: Boolean get() = traversal.canAddIncrementalClauses

    internal fun withholdClauseExports() {
        check(rebindable && !closed)
        traversal.withholdClauseExports()
    }

    private inline fun <T> outsideSlices(cancellation: ExecutionControl, operation: () -> T): T = try {
        control.beginUnbounded(cancellation)
        operation()
    } catch (failure: Throwable) {
        closeAfter(failure)
        throw failure
    }

    internal fun prepareIncrementalExtension(newNumBoolVars: Int, cancellation: ExecutionControl): Boolean {
        check(canAddIncrementalClauses)
        return outsideSlices(cancellation) {
            done = null
            rebindPending = false
            traversal.prepareIncrementalExtension(newNumBoolVars)
        }
    }

    internal fun addIncrementalClause(literals: IntArray, cancellation: ExecutionControl): Boolean {
        check(canAddIncrementalClauses)
        return outsideSlices(cancellation) { traversal.addIncrementalClause(literals) }
    }

    internal fun rebind(assumptions: Assumptions, cancellation: ExecutionControl): Boolean {
        check(rebindable && !closed)
        return outsideSlices(cancellation) {
            done = null
            val bound = traversal.rebind(assumptions)
            rebindPending = !bound
            if (bound) this.assumptions = assumptions
            bound
        }
    }

    // Zero-decision root propagation probe for core refinement without triggering clause-exchange traffic.
    internal fun probeAssumptions(assumptions: Assumptions, cancellation: ExecutionControl): SolveResult.Unsat? {
        check(rebindable && !closed)
        return outsideSlices(cancellation) {
            done = null
            val bound = traversal.rebind(assumptions, runClauseExchange = false)
            rebindPending = !bound
            if (!bound) return null
            this.assumptions = assumptions
            if (!traversal.hasRootOutcome) return null
            val outcome = traversal.next() ?: return null
            solver.verdictOf(outcome, assumptions, sink, finish = false).also { done = it } as? SolveResult.Unsat
        }
    }

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        done?.let { return it }
        check(!closed) { "search is closed" }
        check(!rebindPending) { "rebind did not complete" }
        if (!control.beginSlice(global, sliceMillis, sliceNodes, skipBudget = traversal.hasRootOutcome)) return null
        traversal.fixedCancellationCadence = slice.workBounded
        try {
            val outcome = traversal.next()
            if (outcome == null) {
                slice.noteOverspend()
                // Restarts sample root fixings too, but an arm that restarts rarely would show none of its own.
                sink.search.observeRootFixed(traversal.rootFixedVariableCount())
                return null
            }
            return solver.verdictOf(
                outcome,
                assumptions,
                sink,
                finish = !rebindable,
            ).also {
                done = it
                if (!rebindable) close()
            }
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        if (done == null || rebindable) sink.stop()
        traversal.close()
    }

    private fun closeAfter(failure: Throwable) {
        failure.suppressing { close() }
    }
}
