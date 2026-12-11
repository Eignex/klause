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
        clauses.onRestart(session)
        if (session.pendingClauseAttachments > previous) {
            fixpoint = cp.prepareRestartClauseImports(context as SearchSession)
        }
    }

    fun advance(context: SearchContext, pausable: Boolean): SearchRunDisposition {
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
        return if (pausable) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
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
