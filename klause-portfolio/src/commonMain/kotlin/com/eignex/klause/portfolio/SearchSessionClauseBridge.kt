package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.SearchClauseExchange
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.LongHashSet

// Bridges a `SearchSession` to a portfolio `SharedClausePool` for root-valid Boolean learned clauses.
// Keeps `solver.search` independent of `portfolio` and `propagation`.
@InternalKlauseApi
class SearchSessionClauseBridge(
    private val pool: SharedClausePool,
    private val origin: Int,
    // Dynamic atoms belong to one worker. Only source Booleans can cross the pool in either direction.
    private val sourceBoolCount: Int,
    private val cancelled: () -> Boolean = { false },
) : SearchClauseExchange {
    private var cursor = 0L
    private val seen = LongHashSet()
    private val pendingExport = ArrayList<SharedClause>()
    private var closed = false

    override fun onLearnedClause(literals: IntArray, lbd: Int) {
        if (closed || literals.isEmpty() || lbd > pool.shareMaxLbd || literals.size > pool.shareMaxLen) return
        if (!withinSource(literals)) return
        if (pendingExport.size >= SEARCH_CLAUSE_EXPORT_FLUSH_BATCH) {
            flushExports()
            if (pendingExport.size >= SEARCH_CLAUSE_EXPORT_FLUSH_BATCH) return
        }
        val clause = SharedClause(literals.copyOf(), emptyLongArray(), lbd)
        if (!seen.add(clause.key)) return
        pendingExport.add(clause)
        if (pendingExport.size >= SEARCH_CLAUSE_EXPORT_FLUSH_BATCH) {
            flushExports()
        }
    }

    override fun onExchangeAtRoot(importClause: (IntArray) -> Unit) {
        if (closed) return
        flushExports()
        val drained = pool.drainSince(cursor)
        for (i in drained.clauses.indices) {
            if (cancelled()) return
            val clause = drained.clauses[i]
            if (clause.atomQuads.isNotEmpty() || clause.pb != null || clause.boolLits.isEmpty()) continue
            if (withinSource(clause.boolLits) && seen.add(clause.key)) importClause(clause.boolLits)
        }
        cursor = drained.cursor
    }

    override fun onPause() {
        if (!closed) flushExports()
    }

    override fun onClose() {
        if (closed) return
        closed = true
        flushExports()
        pendingExport.clear()
        seen.release()
        cursor = 0L
    }

    private fun flushExports() {
        if (pendingExport.isEmpty() || cancelled()) return
        val batch = pendingExport.toList()
        pendingExport.clear()
        pool.publish(batch, origin = origin, cancelled = cancelled)
    }

    private fun withinSource(literals: IntArray): Boolean {
        for (literal in literals) {
            val variable = Lit.variable(literal)
            if (variable < 0 || variable >= sourceBoolCount) return false
        }
        return true
    }
}
