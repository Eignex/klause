package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.lp.bounding.LpNogoodPool
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.LearnedConstraint
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchModelContinuation
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchRunLifecycle
import com.eignex.klause.solver.search.SearchTraversalPolicy
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.pollStop

internal abstract class FiniteTraversalPolicy(
    private val finite: CpSearchComponent,
    private val controls: BacktrackParams,
    stats: SearchStatsSink?,
    tuning: BacktrackTuning,
    rebindable: Boolean,
) : SearchTraversalPolicy, SearchRunLifecycle {
    final override val lifecycle: SearchRunLifecycle get() = this
    final override val booleanBranching = BooleanBranching.None
    final override val modelContinuation = if (rebindable) SearchModelContinuation.Chronological
    else SearchModelContinuation.BlockAtRoot

    val restart = ConflictCountingRestart(RestartSchedule.from(controls))
    val restartImports = RestartClauseImports(finite)
    var clauseExchangeEnded = false
    private val state get() = finite.session
    private val inprocessing = Inprocessing.from(controls, stats, tuning)
    private val learnedStore = LearnedStoreSchedule(tuning)
    private var maintenance = controls

    protected abstract val lpNogoods: LpNogoodPool?
    protected abstract val scopeNogoodsToBinding: Boolean
    protected abstract val sliced: Boolean
    protected abstract fun pauses(): Boolean
    protected abstract fun continueCap(context: SearchContext): Boolean
    protected abstract fun interruptedCap(): SearchRunDisposition
    protected open fun beforeRestartMaintenance(): SearchRunDisposition = SearchRunDisposition.Continue
    protected abstract fun afterRestartMaintenance(): SearchRunDisposition
    protected open fun afterResume(): SearchRunDisposition = SearchRunDisposition.Continue

    fun resetMaintenance(stats: SearchStatsSink?, query: BacktrackParams? = null) {
        // Sweeps report to the current query's listener even when the session survives a rebind.
        if (query != null) maintenance = controls.copy(onEvent = query.onEvent)
        inprocessing?.reset(stats)
        learnedStore.reset()
    }

    fun releaseRetainedState() {
        inprocessing?.reset()
        restartImports.release()
    }

    fun simplify(context: SearchContext, restarting: Boolean): SearchRunDisposition {
        learnedStore.run(state, maintenance, inprocessing?.retainsPublication == true, restart.conflicts)
        if (context.decisionLevel != 0) return SearchRunDisposition.Continue
        val refresh = if (restarting) inprocessing?.onRestart(state, controls)
        else inprocessing?.onRoot(state, controls)
        if (state.isUnsatAtRoot) return SearchRunDisposition.Exhausted
        if (refresh != true) return SearchRunDisposition.Continue
        return when (checkNotNull(inprocessing).refreshRoot(finite, context, controls)) {
            null -> if (sliced) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
            is ComponentResult.Conflict -> SearchRunDisposition.Exhausted
            ComponentResult.Indeterminate -> interruption()
            ComponentResult.Consistent -> SearchRunDisposition.Continue
        }
    }

    // Null when the node goes on. An exhausted root has no frame left to try, so pruning it exhausts the search.
    fun nodeStop(step: SearchRunDisposition): SearchNodeDisposition? = when (step) {
        SearchRunDisposition.Continue -> null
        SearchRunDisposition.Exhausted -> SearchNodeDisposition.Prune
        SearchRunDisposition.Pause -> SearchNodeDisposition.Pause
        SearchRunDisposition.Indeterminate -> SearchNodeDisposition.Indeterminate
    }

    fun refutedByLp(backjump: LearnedConstraint?, stats: LpStatsSink?): SearchNodeDisposition {
        val learned = finite.mappedLearnedConstraint(backjump)
        if (learned == null || !learned.asserting || state.learnedConstraintSatisfied(learned)) {
            return SearchNodeDisposition.Prune
        }
        stats?.observeBackjump()
        return SearchNodeDisposition.Backjump(LpLearnedConflict(learned, finite))
    }

    fun drainLpNogoods(): Boolean {
        val pool = lpNogoods ?: return false
        for (entry in pool.drain()) {
            val nogood = entry.literals
            if (scopeNogoodsToBinding && state.bindingInForce) {
                // A repair's conditional clauses retire with the binding and cannot be published.
                if (entry.registered) continue
                val scoped = state.bindingScopedClause(nogood) ?: continue
                if (scoped.isEmpty()) return true
                val result = state.addLearnedClause(Clause(scoped), scoped.size)
                if (result is PropagationResult.Unsat) return true
                continue
            }
            if (!entry.registered) {
                val result = state.addLearnedClause(Clause(nogood), nogood.size, permanent = true)
                if (result is PropagationResult.Unsat) return true
            }
            if (!state.withholdsExports) {
                controls.clauseExchange?.publishGlobal(state.asSharedClause(nogood, nogood.size))
            }
        }
        return false
    }

    final override fun onRestart(context: SearchContext): SearchRunDisposition {
        if (drainLpNogoods()) return SearchRunDisposition.Exhausted
        controls.clauseExchange?.let { restartImports.exchange(it, context) }
        return finishRestart(context)
    }

    private fun finishRestart(context: SearchContext): SearchRunDisposition {
        val imports = restartImports.advance(context)
        if (imports == SearchRunDisposition.Pause) return interruption()
        if (imports != SearchRunDisposition.Continue) return imports
        val bound = beforeRestartMaintenance()
        if (bound != SearchRunDisposition.Continue) return bound
        return maintain(context, restarting = true)
    }

    final override fun onResume(context: SearchContext): SearchRunDisposition {
        if (restartImports.pending) return finishRestart(context)
        val result = maintain(context, restarting = false)
        return if (result == SearchRunDisposition.Continue) afterResume() else result
    }

    private fun maintain(context: SearchContext, restarting: Boolean): SearchRunDisposition {
        var cursor = state.nativeCapContinuationCursor
        var heap = state.nativeCapContinuationHeap
        var operation = state.nativeCapContinuationOperation
        if (restarting || (context.decisionLevel == 0 && continueCap(context) && state.nativeCapWindowPending)) {
            forgetIfOverCap(state, maintenance, inprocessing?.retainsPublication == true, learnedStore::capInterval)
        }
        val simplified = simplify(context, restarting)
        if (simplified != SearchRunDisposition.Continue) return simplified
        if (restarting) {
            val result = afterRestartMaintenance()
            if (result != SearchRunDisposition.Continue) return result
        }
        // Keep advancing productive windows in this slice so admissions cannot outrun retirement.
        while (state.nativeCapWindowPending && continueCap(context) &&
            (state.nativeCapContinuationCursor != cursor || state.nativeCapContinuationHeap != heap ||
                state.nativeCapContinuationOperation != operation)
        ) {
            if (controls.cancellation.pollStop()) return interruptedCap()
            cursor = state.nativeCapContinuationCursor
            heap = state.nativeCapContinuationHeap
            operation = state.nativeCapContinuationOperation
            forgetIfOverCap(state, maintenance, inprocessing?.retainsPublication == true, learnedStore::capInterval)
        }
        return SearchRunDisposition.Continue
    }

    protected fun interruption(): SearchRunDisposition =
        if (pauses()) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate

    final override fun onCancellation(context: SearchContext): SearchRunDisposition {
        clauseExchangeEnded = true
        controls.clauseExchange?.onSearchEnd(state)
        return interruption()
    }
}
