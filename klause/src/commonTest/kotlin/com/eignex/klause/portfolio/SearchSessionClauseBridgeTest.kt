package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.arrays.emptyLongArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class SearchSessionClauseBridgeTest {

    @Test
    fun `peer sessions should exchange learned clauses at root boundaries and propagate consequences`() {
        val pool = SharedClausePool(booleanOnly = true)
        val producer = SearchSession(emptyList())
        val consumer = SearchSession(
            listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(1, 2))))),
        )
        producer.attachClauseExchange(SearchSessionClauseBridge(pool, origin = 0, maxExportBoolVars = 4))
        consumer.attachClauseExchange(SearchSessionClauseBridge(pool, origin = 1, maxExportBoolVars = 4))
        assertIs<ComponentResult.Consistent>(producer.initialize())
        assertIs<ComponentResult.Consistent>(consumer.initialize())

        producer.learn(SearchExplanation(intArrayOf(0)))
        assertIs<ComponentResult.Consistent>(producer.restart())

        assertIs<ComponentResult.Consistent>(consumer.restart())
        assertEquals(true, consumer.boolValue(0))
        assertEquals(true, consumer.boolValue(1))

        producer.releaseLearning()
        consumer.releaseLearning()
    }

    @Test
    fun `imported refuting unit clause should refute peer session at root`() {
        val pool = SharedClausePool(booleanOnly = true)
        val producer = SearchSession(emptyList())
        val consumer = SearchSession(listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(1))))))
        producer.attachClauseExchange(SearchSessionClauseBridge(pool, origin = 0, maxExportBoolVars = 2))
        consumer.attachClauseExchange(SearchSessionClauseBridge(pool, origin = 1, maxExportBoolVars = 2))
        assertIs<ComponentResult.Consistent>(producer.initialize())
        assertIs<ComponentResult.Consistent>(consumer.initialize())
        assertEquals(false, consumer.boolValue(0))

        producer.learn(SearchExplanation(intArrayOf(0)))
        assertIs<ComponentResult.Consistent>(producer.restart())

        assertIs<ComponentResult.Conflict>(consumer.restart())
        producer.releaseLearning()
        consumer.releaseLearning()
    }

    @Test
    fun `bridge should filter clauses by variable bounds LBD length and non Boolean payload`() {
        val pool = SharedClausePool(booleanOnly = false)
        val bridge = SearchSessionClauseBridge(
            pool = pool,
            origin = 0,
            maxLbd = 2,
            maxLen = 3,
            maxExportBoolVars = 2,
            maxImportBoolVars = 2,
        )

        bridge.onLearnedClause(intArrayOf(0, 2), lbd = 3)
        bridge.onLearnedClause(intArrayOf(0, 2, 4, 6), lbd = 1)
        bridge.onLearnedClause(intArrayOf(0, 4), lbd = 1)
        bridge.onPause()
        assertEquals(0, pool.drainSince(0L).clauses.size)

        pool.publish(
            listOf(
                SharedClause(intArrayOf(0), longArrayOf(0L, 0L, 1L, 0L), lbd = 1),
                SharedClause.compactPb(intArrayOf(0, 2), longArrayOf(1L, 1L), degree = 1L, lbd = 1),
                SharedClause(intArrayOf(0, 4), emptyLongArray(), lbd = 1),
                SharedClause(intArrayOf(0, 2), emptyLongArray(), lbd = 1),
            ),
            origin = 1,
        )

        val imported = mutableListOf<IntArray>()
        bridge.onExchangeAtRoot { imported += it.copyOf() }
        assertEquals(1, imported.size)
        assertEquals(listOf(0, 2), imported[0].toList())

        val secondImport = mutableListOf<IntArray>()
        bridge.onExchangeAtRoot { secondImport += it.copyOf() }
        assertEquals(0, secondImport.size)
        bridge.onClose()
    }

    @Test
    fun `pause should export buffered clauses at non root levels without importing`() {
        val pool = SharedClausePool(booleanOnly = true)
        val session = SearchSession(emptyList())
        val bridge = SearchSessionClauseBridge(pool, origin = 0, maxExportBoolVars = 4)
        session.attachClauseExchange(bridge)
        assertIs<ComponentResult.Consistent>(session.initialize())

        pool.publish(listOf(SharedClause(intArrayOf(6), emptyLongArray(), lbd = 1)), origin = 1)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        session.learn(SearchExplanation(intArrayOf(2, 4)))

        session.flushClauseExchange()
        assertEquals(2, pool.drainSince(0L).clauses.size)
        assertNull(session.boolValue(3))

        assertIs<ComponentResult.Consistent>(session.restart())
        assertEquals(true, session.boolValue(3))
        session.releaseLearning()
    }

    @Test
    fun `batch threshold should flush exports automatically before restart`() {
        val pool = SharedClausePool(booleanOnly = true)
        val bridge = SearchSessionClauseBridge(pool, origin = 0, maxExportBoolVars = 256)

        for (i in 0 until SEARCH_CLAUSE_EXPORT_FLUSH_BATCH) {
            bridge.onLearnedClause(intArrayOf(i shl 1), lbd = 1)
        }

        assertEquals(SEARCH_CLAUSE_EXPORT_FLUSH_BATCH, pool.drainSince(0L).clauses.size)
        bridge.onClose()
    }
}
