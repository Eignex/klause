package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs

class WatchedLiteralPoolTest {
    private class RecordingWatchHost(
        private val stopAfterImplications: Int = Int.MAX_VALUE,
    ) : ClauseWatchHost {
        private val assigned = HashMap<Int, Boolean>()
        val impliedLiterals = ArrayList<Int>()
        val conflictedClauses = ArrayList<Int>()

        fun assignLiteral(literal: Int, value: Boolean) {
            assigned[literal ushr 1] = if ((literal and 1) == 0) value else !value
        }

        fun unassignLiteral(literal: Int) {
            assigned.remove(literal ushr 1)
        }

        override fun truth(literal: Int): Boolean? {
            val variableValue = assigned[literal ushr 1] ?: return null
            return if ((literal and 1) == 0) variableValue else !variableValue
        }

        override fun levelOf(literal: Int): Int = if (assigned.containsKey(literal ushr 1)) 1 else 0

        override fun implied(clause: Int, literal: Int): ComponentResult {
            impliedLiterals.add(literal)
            if (impliedLiterals.size >= stopAfterImplications) return ComponentResult.Indeterminate
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult {
            conflictedClauses.add(clause)
            return ComponentResult.Conflict(SearchExplanation(intArrayOf(clause)))
        }
    }

    @Test
    fun `first watch binary conflict on a large list should preserve every remaining watch`() {
        val suffixCount = 8_000
        val store = WatchedClauseStore(initialClauses = suffixCount + 1, initialLiterals = (suffixCount + 1) * 2)
        val host = RecordingWatchHost()
        val firstClause = store.add(intArrayOf(0, 2))
        assertIs<ComponentResult.Consistent>(store.attach(firstClause, host))
        for (i in 0 until suffixCount) {
            val id = store.add(intArrayOf(0, (i + 2) * 2))
            assertIs<ComponentResult.Consistent>(store.attach(id, host))
        }
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)

        repeat(2_000) {
            assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        }
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertEquals(2_000, host.conflictedClauses.size)
        assertEquals(suffixCount + 1, host.impliedLiterals.size)
        assertEquals(2, host.impliedLiterals[0])
        assertEquals(4, host.impliedLiterals[1])
        assertEquals((suffixCount + 1) * 2, host.impliedLiterals[suffixCount])
    }

    @Test
    fun `first watch non binary conflict should keep suffix watches intact`() {
        val store = WatchedClauseStore(initialClauses = 4, initialLiterals = 12)
        val host = RecordingWatchHost()
        val conflictClause = store.add(intArrayOf(0, 2, 4))
        val tailA = store.add(intArrayOf(0, 6))
        val tailB = store.add(intArrayOf(0, 8))
        assertIs<ComponentResult.Consistent>(store.attach(conflictClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailA, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailB, host))
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)
        host.assignLiteral(4, false)

        assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertContentEquals(intArrayOf(2, 6, 8), host.impliedLiterals.toIntArray())
    }

    @Test
    fun `mixed watch move hole and early conflict should compact holes and preserve suffix order`() {
        val store = WatchedClauseStore(initialClauses = 4, initialLiterals = 12)
        val host = RecordingWatchHost()
        val movableClause = store.add(intArrayOf(0, 4, 6))
        val conflictClause = store.add(intArrayOf(0, 2))
        val tailA = store.add(intArrayOf(0, 8))
        val tailB = store.add(intArrayOf(0, 10))
        assertIs<ComponentResult.Consistent>(store.attach(movableClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(conflictClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailA, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailB, host))
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)

        assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertContentEquals(intArrayOf(2, 8, 10), host.impliedLiterals.toIntArray())
        host.impliedLiterals.clear()
        host.assignLiteral(6, false)
        assertIs<ComponentResult.Consistent>(store.propagate(6, host))
        assertContentEquals(intArrayOf(4), host.impliedLiterals.toIntArray())
    }

    @Test
    fun `early indeterminate stop should preserve suffix watches with and without holes`() {
        for (withLeadingHole in listOf(false, true)) {
            val store = WatchedClauseStore(initialClauses = 4, initialLiterals = 12)
            val stoppingHost = RecordingWatchHost(stopAfterImplications = 1)
            if (withLeadingHole) {
                val movable = store.add(intArrayOf(0, 12, 14))
                assertIs<ComponentResult.Consistent>(store.attach(movable, stoppingHost))
            }
            val first = store.add(intArrayOf(0, 2))
            val second = store.add(intArrayOf(0, 4))
            val third = store.add(intArrayOf(0, 6))
            assertIs<ComponentResult.Consistent>(store.attach(first, stoppingHost))
            assertIs<ComponentResult.Consistent>(store.attach(second, stoppingHost))
            assertIs<ComponentResult.Consistent>(store.attach(third, stoppingHost))
            stoppingHost.assignLiteral(0, false)

            assertIs<ComponentResult.Indeterminate>(store.propagate(0, stoppingHost))
            assertContentEquals(intArrayOf(2), stoppingHost.impliedLiterals.toIntArray())

            val resumingHost = RecordingWatchHost()
            resumingHost.assignLiteral(0, false)
            assertIs<ComponentResult.Consistent>(store.propagate(0, resumingHost))
            assertContentEquals(intArrayOf(2, 4, 6), resumingHost.impliedLiterals.toIntArray())
        }
    }
}
