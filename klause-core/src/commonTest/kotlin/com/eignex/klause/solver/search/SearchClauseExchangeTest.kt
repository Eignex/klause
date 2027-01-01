package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchClauseExchangeTest {
    @Test
    fun `search session should invoke clause exchange hooks without exporting imported or scoped clauses`() {
        val exported = mutableListOf<Pair<IntArray, Int>>()
        var closed = false
        var pendingImport: IntArray? = null
        val session = SearchSession(emptyList())
        session.attachClauseExchange(
            object : SearchClauseExchange {
                override fun onLearnedClause(literals: IntArray, lbd: Int) {
                    exported += literals.copyOf() to lbd
                }

                override fun onExchangeAtRoot(importClause: (IntArray) -> Unit) {
                    pendingImport?.let {
                        pendingImport = null
                        importClause(it)
                    }
                }

                override fun onClose() {
                    closed = true
                }
            },
        )
        assertIs<ComponentResult.Consistent>(session.initialize())

        session.learn(SearchExplanation(intArrayOf(0, 2)))
        assertEquals(1, exported.size)
        assertContentEquals(intArrayOf(0, 2), exported[0].first)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(4)))
        session.beginBindingScope()
        session.learn(SearchExplanation(intArrayOf(1, 3)))
        session.popTo(0)
        session.endBindingScope()
        assertEquals(1, exported.size)

        pendingImport = intArrayOf(6)
        assertIs<ComponentResult.Consistent>(session.restart())
        assertEquals(true, session.boolValue(3))
        assertEquals(1, exported.size)

        session.releaseLearning()
        assertTrue(closed)
    }
}
