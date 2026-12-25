package com.eignex.klause.portfolio

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SharedClausePoolReclamationTest {
    @Test
    fun `compaction should keep low-LBD clauses over high-LBD ones`() {
        val pool = SharedClausePool(cap = 4)
        val keep = sharedPoolTestClause(0, lbd = 1)
        val drop = sharedPoolTestClause(10, lbd = 9)
        pool.publish(listOf(keep, drop, sharedPoolTestClause(20, lbd = 8), sharedPoolTestClause(30, lbd = 7)))
        pool.publish(listOf(sharedPoolTestClause(100, lbd = 2)))
        val kept = pool.drainSince(0).clauses.map { it.key }.toSet()
        assertTrue(keep.key in kept)
        assertTrue(drop.key !in kept)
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
    fun `an overflowing publication cancelled at any charge should leave a whole generation`() {
        val clauses = (0 until 4).map { sharedPoolTestClause(it * 10, it) }
        fun fullPool() = SharedClausePool(cap = 4).also { pool ->
            clauses.forEachIndexed { origin, clause -> pool.publish(listOf(clause), origin = origin) }
        }
        val overflow = sharedPoolTestClause(100, 1)
        val before = fullPool().drainSince(0)
        val compacted = fullPool()
        var complete = 0
        assertEquals(1, compacted.publish(listOf(overflow), charge = { complete++ }))
        val survivors = compacted.drainSince(0).clauses - overflow

        val replaced = (0..complete).map { cancelAt ->
            val pool = fullPool()
            var charged = 0
            pool.publish(listOf(overflow), cancelled = { charged >= cancelAt }, charge = { charged++ })
            val after = pool.drainSince(0)
            if (after.cursor == before.cursor) {
                assertEquals(before.clauses, after.clauses)
                assertContentEquals(before.origins, after.origins)
            } else {
                assertEquals(survivors, after.clauses - overflow)
            }
            after.cursor != before.cursor
        }

        assertEquals(setOf(false, true), replaced.toSet())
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

    @Test
    fun `a cancelled publication preserves the previous batch`() {
        val pool = SharedClausePool(cap = 16)
        val first = sharedPoolTestClause(0, 1)
        pool.publish(listOf(first))
        var charged = 0

        val accepted = pool.publish(listOf(sharedPoolTestClause(10, 1)),
            cancelled = { charged >= 10 }, charge = { charged++ })

        assertEquals(0, accepted)
        assertEquals(listOf(first), pool.drainSince(0).clauses)
    }
}
