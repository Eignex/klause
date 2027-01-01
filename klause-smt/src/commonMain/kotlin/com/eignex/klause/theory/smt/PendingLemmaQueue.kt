package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation

// Globally valid clauses waiting for the engine to take them. A flush cut short by cancellation keeps the clause it
// stopped on, so the next flush adds it again.
internal class PendingLemmaQueue {
    private val clauses = ArrayDeque<IntArray>()

    fun isEmpty(): Boolean = clauses.isEmpty()

    fun isNotEmpty(): Boolean = clauses.isNotEmpty()

    fun add(clause: IntArray) {
        clauses.addLast(clause)
    }

    fun clear() {
        clauses.clear()
    }

    fun flush(context: SearchContext): ComponentResult {
        while (clauses.isNotEmpty()) {
            val result = context.addLemma(SearchExplanation(clauses.first()))
            if (result is ComponentResult.Indeterminate) return result
            clauses.removeFirst()
            if (result is ComponentResult.Conflict) return result
        }
        return ComponentResult.Consistent
    }
}
