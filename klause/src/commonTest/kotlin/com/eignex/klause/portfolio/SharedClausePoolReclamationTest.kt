package com.eignex.klause.portfolio

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SharedClausePoolReclamationTest {
    @Test
    fun `compaction should not redrain surviving clauses for an up to date cursor`() {
        val pool = SharedClausePool(cap = 16, booleanOnly = true)
        pool.publish((0 until 16).map { sharedPoolTestClause(it * 2, lbd = (it % 4) + 1) }, origin = 1)
        val before = pool.drainSince(0)
        assertEquals(16, before.clauses.size)

        val afterOverflow = sharedPoolTestClause(200, lbd = 2)
        assertEquals(1, pool.publish(listOf(afterOverflow), origin = 2))

        val delta = pool.drainSince(before.cursor)
        assertEquals(listOf(afterOverflow.key), delta.clauses.map { it.key })
        assertContentEquals(intArrayOf(2), delta.origins)
        assertTrue(pool.drainSince(delta.cursor).clauses.isEmpty())
    }

    @Test
    fun `compaction should preserve unit index and monotonic unit cursors`() {
        val pool = SharedClausePool(cap = 8, booleanOnly = true)
        val unitA = SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), lbd = 1)
        val unitB = SharedClause(intArrayOf(Lit.make(1, true)), LongArray(0), lbd = 1)
        val nonUnits = (0 until 6).map { sharedPoolTestClause(10 + it * 2, lbd = 4) }
        pool.publish(listOf(unitA) + nonUnits + listOf(unitB), origin = 1)
        val beforeUnits = pool.drainUnitsSince(0)
        assertEquals(listOf(unitA.key, unitB.key), beforeUnits.clauses.map { it.key })

        val unitC = SharedClause(intArrayOf(Lit.make(2, true)), LongArray(0), lbd = 1)
        assertEquals(1, pool.publish(listOf(unitC), origin = 2))

        val delta = pool.drainUnitsSince(beforeUnits.cursor)
        assertEquals(listOf(unitC.key), delta.clauses.map { it.key })
        assertContentEquals(intArrayOf(2), delta.origins)

        val allUnits = pool.drainUnitsSince(0)
        val survivingUnits = pool.drainSince(0).clauses.filter { it.boolLits.size == 1 && it.atomQuads.isEmpty() }
        assertEquals(survivingUnits.map { it.key }, allUnits.clauses.map { it.key })
    }

    @Test
    fun `bucketed compaction should match exact lbd length and insertion order across overflow buckets`() {
        val pool = SharedClausePool(cap = 10, booleanOnly = true)
        val globalHighLbd = SharedClause(IntArray(18) { Lit.make(it, true) }, LongArray(0), lbd = 25)
        val lbd1Len2 = SharedClause(intArrayOf(Lit.make(20, true), Lit.make(21, true)), LongArray(0), lbd = 1)
        val lbd1Len16 = SharedClause(IntArray(16) { Lit.make(30 + it, true) }, LongArray(0), lbd = 1)
        val lbd1Len18 = SharedClause(IntArray(18) { Lit.make(50 + it, true) }, LongArray(0), lbd = 1)
        val lbd2Len2 = SharedClause(intArrayOf(Lit.make(70, true), Lit.make(71, true)), LongArray(0), lbd = 2)
        val lbd2Len3A = SharedClause(
            intArrayOf(Lit.make(72, true), Lit.make(73, true), Lit.make(74, true)), LongArray(0), lbd = 2,
        )
        val lbd2Len3B = SharedClause(
            intArrayOf(Lit.make(75, true), Lit.make(76, true), Lit.make(77, true)), LongArray(0), lbd = 2,
        )
        val lbd20Len2 = SharedClause(intArrayOf(Lit.make(80, true), Lit.make(81, true)), LongArray(0), lbd = 20)
        val lbd18Len2 = SharedClause(intArrayOf(Lit.make(82, true), Lit.make(83, true)), LongArray(0), lbd = 18)
        val lbd3Len2 = SharedClause(intArrayOf(Lit.make(84, true), Lit.make(85, true)), LongArray(0), lbd = 3)

        pool.publish(listOf(globalHighLbd), origin = 1, isGlobal = true)
        pool.publish(
            listOf(lbd20Len2, lbd2Len3A, lbd1Len18, lbd3Len2, lbd1Len2, lbd2Len2, lbd1Len16, lbd2Len3B, lbd18Len2),
            origin = 2,
        )
        val trigger = SharedClause(intArrayOf(Lit.make(90, true), Lit.make(91, true)), LongArray(0), lbd = 4)
        assertEquals(1, pool.publish(listOf(trigger), origin = 3))

        // Top 5 of the 10 pre-compaction clauses are:
        // globalHighLbd (global), lbd1Len2 (1,2), lbd1Len16 (1,16), lbd1Len18 (1,18), lbd2Len2 (2,2),
        // preserved in insertion order, followed by trigger.
        val expected = listOf(globalHighLbd, lbd1Len18, lbd1Len2, lbd2Len2, lbd1Len16, trigger).map { it.key }
        assertEquals(expected, pool.drainSince(0).clauses.map { it.key })
    }

    @Test
    fun `compaction should retain a global nogood ahead of better-LBD glue`() {
        val pool = SharedClausePool(cap = 4)
        val global = sharedPoolTestClause(0, lbd = 9, len = 6)
        pool.publish(listOf(global), isGlobal = true)
        pool.publish((1..3).map { sharedPoolTestClause(it * 10, lbd = 1) })
        pool.publish(listOf(sharedPoolTestClause(100, lbd = 1)))
        val kept = pool.drainSince(0).clauses.map { it.key }.toSet()
        assertTrue(global.key in kept)
    }

    @Test
    fun `a stale cursor should re-drain the compacted pool without duplicate imports`() {
        val problem = boolProblem(200)
        val pool = SharedClausePool(cap = 4)
        val exchange = PoolClauseExchange(pool)
        val session = PropagationSession(problem)

        pool.publish(listOf(sharedPoolTestClause(0, lbd = 1)))
        exchange.onRestart(session)
        val imported = session.learnedClauseCount
        pool.publish((1..8).map { sharedPoolTestClause(it * 10, lbd = it) })

        exchange.onRestart(session)
        val repeat = pool.drainSince(0).clauses.count { it.key == sharedPoolTestClause(0, lbd = 1).key }
        assertEquals(
            imported + pool.drainSince(0).clauses.size - repeat,
            session.learnedClauseCount,
        )
    }

    @Test
    fun `an evicted key should be able to re-enter the pool`() {
        val pool = SharedClausePool(cap = 4)
        val evictee = sharedPoolTestClause(0, lbd = 9)
        pool.publish(listOf(evictee))
        pool.publish((1..3).map { sharedPoolTestClause(it * 10, lbd = 1) })
        pool.publish(listOf(sharedPoolTestClause(100, lbd = 1)))
        var kept = pool.drainSince(0).clauses.map { it.key }.toSet()
        assertTrue(evictee.key !in kept)
        pool.publish(listOf(evictee))
        kept = pool.drainSince(0).clauses.map { it.key }.toSet()
        assertTrue(evictee.key in kept)
    }

    @Test
    fun `compaction should keep each surviving clause with its origin`() {
        val pool = SharedClausePool(cap = 4)
        pool.publish(listOf(sharedPoolTestClause(0, lbd = 9)), origin = 0)
        pool.publish(listOf(sharedPoolTestClause(10, lbd = 1)), origin = 1)
        pool.publish(listOf(sharedPoolTestClause(20, lbd = 8)), origin = 2)
        pool.publish(listOf(sharedPoolTestClause(30, lbd = 2)), origin = 3)
        pool.publish(listOf(sharedPoolTestClause(40, lbd = 9)), origin = 4)

        val drained = pool.drainSince(0)

        val lbdByOrigin = drained.clauses.indices.associate { drained.origins[it] to drained.clauses[it].lbd }
        assertEquals(mapOf(1 to 1, 3 to 2, 4 to 9), lbdByOrigin)
    }

    @Test
    fun `tiny compaction allowances preserve the current generation and clauses`() {
        for ((work, scratch) in listOf(0L to 1_000, 1_000L to 0, 12L to 1_000)) {
            val pool = SharedClausePool(cap = 4)
            pool.publish((0 until 4).map { sharedPoolTestClause(it * 10, it) })
            val before = pool.drainSince(0)
            var charged = 0L

            val published = pool.publish(listOf(sharedPoolTestClause(100, 1)),
                maxWork = work, maxScratchEntries = scratch, charge = { charged++ })

            assertEquals(0, published)
            assertEquals(before.cursor, pool.drainSince(0).cursor)
            assertEquals(before.clauses, pool.drainSince(0).clauses)
            assertTrue(charged <= work)
        }
    }

    @Test
    fun `an overflowing publication cancelled before or after compaction should leave a whole generation`() {
        val clauses = (0 until 4).map { sharedPoolTestClause(it * 10, it) }
        fun fullPool() = SharedClausePool(cap = 4).also { pool ->
            clauses.forEachIndexed { origin, clause -> pool.publish(listOf(clause), origin = origin) }
        }
        val overflow = sharedPoolTestClause(100, 1)
        val before = fullPool().drainSince(0)
        val compacted = fullPool()
        var complete = 0
        assertEquals(1, compacted.publish(listOf(overflow), charge = { complete++ }))
        fun afterCancelling(cancelAt: Int): SharedClausePool.Drained {
            val pool = fullPool()
            var charged = 0
            pool.publish(listOf(overflow), cancelled = { charged >= cancelAt }, charge = { charged++ })
            return pool.drainSince(0)
        }

        val beforeSwap = afterCancelling(complete / 2)
        val afterSwap = afterCancelling(complete)

        assertEquals(before.cursor, beforeSwap.cursor)
        assertEquals(before.clauses, beforeSwap.clauses)
        assertContentEquals(before.origins, beforeSwap.origins)
        assertEquals(compacted.drainSince(0).clauses, afterSwap.clauses)
    }

    @Test
    fun `pool compaction preserves imports across suspension for either store`() {
        for (native in listOf(false, true)) {
            val pool = SharedClausePool(cap = 4, booleanOnly = true)
            val exchange = PoolClauseExchange(pool, origin = 1)
            val problem = Problem(128, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            exchange.onSearchStart(session)
            repeat(12) {
                pool.publish(listOf(sharedPoolTestClause(it * 4, 1)), origin = 2)
                exchange.onRestart(session)
            }
            exchange.onSearchEnd(session)
            val count = session.learnedClauseCount

            exchange.onSearchStart(session)

            assertEquals(count, session.learnedClauseCount)
            assertTrue(count > pool.drainSince(0).clauses.size)
            exchange.onSearchClose(session)
            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertEquals(pool.drainSince(0).clauses.size, fresh.learnedClauseCount)
        }
    }
}
