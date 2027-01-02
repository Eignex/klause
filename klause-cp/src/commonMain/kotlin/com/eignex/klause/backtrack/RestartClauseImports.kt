package com.eignex.klause.backtrack

import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchSession

internal class RestartClauseImports(private val cp: CpSearchComponent) {
    private var fixpoint: Iterator<ComponentResult?>? = null
    val pending: Boolean get() = fixpoint != null

    fun exchange(clauses: ClauseExchange, context: SearchContext) {
        val session = cp.session
        val previous = session.pendingClauseAttachments
        val previousUndoTop = session.explanationState.undoTop
        clauses.onRestart(session)
        val native = session.explanationState.nativeEngine
        if (session.pendingClauseAttachments > previous || session.hasPendingUnits ||
            (native != null && !native.isQuiescentAtRoot)
        ) {
            fixpoint = cp.prepareRestartClauseImports(context as SearchSession, previousUndoTop)
        }
    }

    fun advance(context: SearchContext): SearchRunDisposition {
        val root = fixpoint ?: return SearchRunDisposition.Continue
        while (!context.cancelled()) {
            val result = root.next() ?: continue
            fixpoint = null
            return when (result) {
                ComponentResult.Consistent -> SearchRunDisposition.Continue
                is ComponentResult.Conflict -> SearchRunDisposition.Exhausted
                ComponentResult.Indeterminate -> SearchRunDisposition.Indeterminate
            }
        }
        return SearchRunDisposition.Pause
    }

    fun abandon() {
        if (fixpoint == null) return
        fixpoint = null
        cp.session.abandonRestartClauseFixpoint()
    }

    fun release() {
        fixpoint = null
    }
}
