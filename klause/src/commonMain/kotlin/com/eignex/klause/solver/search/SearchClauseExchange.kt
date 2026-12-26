package com.eignex.klause.solver.search

/**
 * Minimal clause-exchange bridge for sharing root-valid Boolean learned clauses between a
 * [SearchSession] and an external portfolio pool without coupling `solver.search` to `portfolio`.
 */
interface SearchClauseExchange {
    /** Observe a newly admitted root-valid learned clause for potential export. */
    fun onLearnedClause(literals: IntArray, lbd: Int) {}

    /**
     * Exchange clauses at a level-0 boundary: flush buffered exports and deliver newly available
     * peer clauses through [importClause].
     */
    fun onExchangeAtRoot(importClause: (IntArray) -> Unit) {}

    /**
     * Flush buffered exports at a cooperative slice pause (any decision level; must not import
     * clauses while decisions are active).
     */
    fun onPause() {}

    /** Flush remaining exports and release bridge-private state when the owning session closes. */
    fun onClose() {}
}
