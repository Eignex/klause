package com.eignex.klause.portfolio

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.SearchClauseExchange
import com.eignex.klause.stats.SharingChannel
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.LongHashSet

// Bridges a `SearchSession` to a portfolio `SharedClausePool` for root-valid Boolean learned clauses.
// Keeps `solver.search` independent of `portfolio` and `propagation`.
internal class SearchSessionClauseBridge(
    private val pool: SharedClausePool,
    private val origin: Int = SharedClausePool.NO_ORIGIN,
    private val maxLbd: Int = pool.shareMaxLbd,
    private val maxLen: Int = pool.shareMaxLen,
    // Private dynamic atoms above the shared model's source Boolean count never leave or enter the worker.
    private val maxExportBoolVars: Int = Int.MAX_VALUE,
    private val maxImportBoolVars: Int = maxExportBoolVars,
    private val meter: SharingMeter? = null,
    private val cancelled: () -> Boolean = { false },
    private val charge: () -> Unit = {},
) : SearchClauseExchange {
    private var cursor = 0L
    private val seen = LongHashSet()
    private val pendingExport = ArrayList<SharedClause>()
    private var closed = false

    override fun onLearnedClause(literals: IntArray, lbd: Int) {
        if (closed || literals.isEmpty() || lbd > maxLbd || literals.size > maxLen) return
        for (literal in literals) {
            val variable = Lit.variable(literal)
            if (variable < 0 || variable >= maxExportBoolVars) return
        }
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

    override fun onExchangeAtRoot(importClause: (IntArray) -> Unit) = metered {
        if (closed) return@metered
        flushExports()
        val drained = pool.drainSince(cursor)
        var imported = 0
        var duplicates = 0
        var interrupted = false
        for (i in drained.clauses.indices) {
            if (cancelled()) {
                interrupted = true
                break
            }
            val clause = drained.clauses[i]
            if (clause.atomQuads.isNotEmpty() || clause.pb != null || clause.boolLits.isEmpty()) continue
            if (!withinImportBounds(clause.boolLits)) continue
            if (seen.add(clause.key)) {
                importClause(clause.boolLits)
                imported++
            } else {
                duplicates++
            }
        }
        if (!interrupted) cursor = drained.cursor
        meter?.clauseCount("inspected", drained.clauses.size.toLong())
        meter?.imported(SharingChannel.Clauses, imported, cursor)
        meter?.duplicates(SharingChannel.Clauses, duplicates)
    }

    override fun onPause() = metered {
        if (!closed) flushExports()
    }

    override fun onClose() = metered {
        if (closed) return@metered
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
        val published = pool.publish(
            batch,
            origin = origin,
            cancelled = cancelled,
            charge = charge,
        )
        meter?.exported(SharingChannel.Clauses, published)
    }

    private fun withinImportBounds(literals: IntArray): Boolean {
        if (maxImportBoolVars == Int.MAX_VALUE) return true
        for (literal in literals) {
            val variable = Lit.variable(literal)
            if (variable < 0 || variable >= maxImportBoolVars) return false
        }
        return true
    }

    private inline fun metered(crossinline block: () -> Unit) {
        val m = meter
        if (m == null) block() else m.timed(SharingChannel.Clauses) { block() }
    }
}
