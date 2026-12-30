package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.addLearnedClause
import com.eignex.klause.propagation.boolReasonClause
import com.eignex.klause.propagation.exportGlueClauses
import com.eignex.klause.propagation.twoIntVars
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SharedClausePoolTest {
    @Test
    fun `Boolean pools retain the same clauses as general pools`() {
        val clauses = (0 until 8).map { sharedPoolTestClause(it * 4, 1) }
        val generic = SharedClausePool()
        val booleans = SharedClausePool(booleanOnly = true)
        generic.publish(clauses, origin = 2)
        booleans.publish(clauses, origin = 2)

        assertEquals(generic.drainSince(0).clauses, booleans.drainSince(0).clauses)
        assertContentEquals(generic.drainSince(0).origins, booleans.drainSince(0).origins)
    }

    @Test
    fun `Boolean pools decline atom payloads`() {
        val pool = SharedClausePool(booleanOnly = true)
        val atoms = SharedClause(IntArray(0), longArrayOf(0, 0, 3, 0), 1)

        val published = pool.publish(listOf(atoms))

        assertEquals(0, published)
        assertTrue(pool.drainSince(0).clauses.isEmpty())
    }

    @Test
    fun `repeated glue export should suppress payload construction without losing later learning`() {
        for (native in listOf(false, true)) {
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
            exchange.onSearchStart(session)
            val first = pool.drainSince(0)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1)

            exchange.onSearchEnd(session)

            assertEquals(listOf(listOf(4, 6)), pool.drainSince(first.cursor).clauses.map { it.boolLits.toList() })
            val consumer = PropagationSession(problem, nativeSat = native)
            PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
            assertEquals(2, consumer.learnedClauseCount)
        }
    }

    @Test
    fun `conditioned exports should withhold permanent scope clauses`() {
        for (native in listOf(false, true)) {
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool).conditioned()
            val session = PropagationSession(problem, nativeSat = native)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1, permanent = true)

            exchange.onSearchStart(session)

            assertEquals(listOf(listOf(0, 2)), pool.drainSince(0).clauses.map { it.boolLits.toList() })
        }
    }

    @Test
    fun `publishGlobal should share a globally-valid nogood the glue export would drop`() {
        val problem = twoIntVars()
        val pool = SharedClausePool()
        val producer = PoolClauseExchange(pool)
        val consumer = PoolClauseExchange(pool)

        val src = PropagationSession(problem)
        val nogood = intArrayOf(src.boundGeLit(0, 3, true), src.boundLeLit(1, 2, true))
        src.addLearnedClause(Clause(nogood), lbd = 9)
        assertTrue(src.exportGlueClauses(maxLbd = 4, maxLen = 8).isEmpty())

        producer.publishGlobal(src.asSharedClause(nogood, lbd = 9))
        val dst = PropagationSession(problem)
        consumer.onRestart(dst)
        assertEquals(1, dst.learnedClauseCount)
    }

    @Test
    fun `publishGlobal should not re-import the publishing arm's own nogood`() {
        val problem = twoIntVars()
        val pool = SharedClausePool()
        val arm = PoolClauseExchange(pool)
        val session = PropagationSession(problem)
        val nogood = intArrayOf(session.boundGeLit(0, 3, true), session.boundLeLit(1, 2, true))

        arm.publishGlobal(session.asSharedClause(nogood, lbd = 9))
        arm.onRestart(session)
        assertEquals(0, session.learnedClauseCount)
    }

    @Test
    fun `pool should de-duplicate by key and advance the cursor`() {
        val pool = SharedClausePool()
        val a = SharedClause(intArrayOf(2, 5), LongArray(0), lbd = 2)
        val b = SharedClause(intArrayOf(4), LongArray(0), lbd = 1)
        val aDup = SharedClause(intArrayOf(2, 5), LongArray(0), lbd = 2)
        val c = SharedClause(IntArray(0), longArrayOf(0, 0, 3, 0), lbd = 1)

        pool.publish(listOf(a, b))
        val first = pool.drainSince(0)
        assertEquals(2, first.clauses.size)
        assertEquals(2L, first.cursor)

        pool.publish(listOf(aDup, c))
        val second = pool.drainSince(first.cursor)
        assertEquals(1, second.clauses.size)
        assertEquals(c.key, second.clauses.single().key)
    }

    @Test
    fun `pool exchange should import peer clauses but not its own`() {
        val problem = twoIntVars()
        val pool = SharedClausePool()
        val a = PortfolioExchangeFixture(problem, pool)
        val b = PortfolioExchangeFixture(problem, pool)

        a.session.addLearnedClause(
            Clause(intArrayOf(a.session.boundGeLit(0, 3, true), a.session.boundLeLit(1, 2, true))),
            lbd = 2,
        )
        a.exchange.onRestart(a.session)
        b.exchange.onRestart(b.session)
        assertEquals(1, b.session.learnedClauseCount)

        val before = a.session.learnedClauseCount
        a.exchange.onRestart(a.session)
        assertEquals(before, a.session.learnedClauseCount)
    }

    @Test
    fun `onSearchStart should re-import the arm's own clauses into a rebuilt session`() {
        val problem = twoIntVars()
        val pool = SharedClausePool()
        val exchange = PoolClauseExchange(pool)

        val seg1 = PropagationSession(problem)
        exchange.onSearchStart(seg1)
        seg1.addLearnedClause(
            Clause(intArrayOf(seg1.boundGeLit(0, 3, true), seg1.boundLeLit(1, 2, true))),
            lbd = 2,
        )
        exchange.onSearchEnd(seg1)

        val seg2 = PropagationSession(problem)
        assertEquals(0, seg2.learnedClauseCount)
        exchange.onSearchStart(seg2)
        assertEquals(1, seg2.learnedClauseCount)
    }

    @Test
    fun `a duplicate at capacity should preserve the generation`() {
        val pool = SharedClausePool(cap = 2)
        val clause = sharedPoolTestClause(0, 1)
        pool.publish(listOf(clause, sharedPoolTestClause(2, 1)))
        val cursor = pool.drainSince(0).cursor

        pool.publish(listOf(clause))

        assertEquals(cursor, pool.drainSince(cursor).cursor)
        assertTrue(pool.drainSince(cursor).clauses.isEmpty())
    }

    @Test
    fun `slow consumers should suppress retained and evicted keys across generations`() {
        for (native in listOf(false, true)) {
            val problem = Problem(128, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(cap = 4)
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            val retained = sharedPoolTestClause(0, 1)
            val evicted = sharedPoolTestClause(2, 9)
            pool.publish(listOf(retained, evicted), origin = 2)
            exchange.onSearchStart(session)
            repeat(16) { round ->
                pool.publish(
                    listOf(sharedPoolTestClause(4 + round * 2, 2), sharedPoolTestClause(40 + round * 2, 2)), origin = 2)
            }
            pool.publish(listOf(evicted), origin = 2)
            exchange.onRestart(session)
            val count = session.learnedClauseCount

            exchange.onRestart(session)

            assertEquals(count, session.learnedClauseCount)
            assertEquals(1, (0 until count).count {
                session.learnedClauseLiterals(it).contentEquals(evicted.boolLits)
            })
        }
    }

    @Test
    fun `retiring producers keep fresh learning available for later consumers`() {
        for (native in listOf(false, true)) {
            for (knownCount in listOf(1, 8)) {
                val problem = Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
                val pool = SharedClausePool()
                pool.publish((0 until knownCount).map { sharedPoolTestClause(it, 1) }, origin = 7)
                val exchange = PoolClauseExchange(pool, origin = 1)
                val session = PropagationSession(problem, nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                exchange.onSearchStart(session)
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
                session.addLearnedClause(Clause(intArrayOf(18, 20)), 1)

                exchange.onSearchClose(session)
                val consumer = PropagationSession(problem, nativeSat = native)
                assertEquals(native, consumer.usesNativeSat)
                PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
                consumer.pinBool(9, false)

                assertEquals(true, consumer.boolValue(10))
            }
        }
    }

    @Test
    fun `retirement publication preserves atom remapping for a later consumer`() {
        val problem = twoIntVars()
        val pool = SharedClausePool()
        val source = PropagationSession(problem)
        val exchange = PoolClauseExchange(pool, origin = 1)
        exchange.onSearchStart(source)
        source.addLearnedClause(Clause(intArrayOf(source.boundGeLit(0, 3, true), source.boundLeLit(1, 2, true))), 1)

        exchange.onSearchClose(source)
        val consumer = PropagationSession(problem)
        consumer.boundGeLit(1, 4, true)
        PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
        consumer.pinIntAtMost(0, 2)

        assertEquals(2L, consumer.intDomain(1).max)
    }

    @Test
    fun `retiring batches retain private deduplication across entry compaction`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(cap = 1)
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            exchange.onSearchStart(session)
            for (literals in listOf(intArrayOf(0, 2), intArrayOf(2, 0), intArrayOf(4, 6), intArrayOf(0, 2))) {
                session.addLearnedClause(Clause(literals), 1)
            }

            exchange.onSearchClose(session)

            assertContentEquals(intArrayOf(4, 6), pool.drainSince(0).clauses.single().boolLits)
        }
    }

    @Test
    fun `unfunded terminal publication leaves the pool empty`() {
        val problem = Problem(4, 0, emptyArray(), emptyList())
        val pool = SharedClausePool(reclamationWork = 0L)
        val exchange = PoolClauseExchange(pool, origin = 1)
        val session = PropagationSession(problem)
        exchange.onSearchStart(session)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

        exchange.onSearchClose(session)

        assertTrue(pool.drainSince(0).clauses.isEmpty())
    }

    @Test
    fun `shared consumption should retain its reason through compaction`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(booleanOnly = true)
            val tally = ContributionTally()
            val exchange = PoolClauseExchange(pool, origin = 1, tally = tally)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.pinBool(0, false)
            assertEquals(true, session.boolValue(1))
            session.forgetLearnedClauses { _, _ -> false }

            exchange.onSearchEnd(session)

            val credited = HashMap<Pair<Contribution, Int>, Double>()
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertEquals(1, session.learnedClauseCount)
            assertEquals(mapOf((Contribution.Clause to 2) to 1.0), credited)
            assertEquals(setOf(0, 2), session.boolReasonClause(1)?.toSet())
        }
    }

    @Test
    fun `cancelled close releases the filter without exporting the store`() {
        for (native in listOf(false, true)) {
            var cancelled = false
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native, cancellation = ExecutionControl { cancelled })
            assertEquals(native, session.usesNativeSat)
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1)
            val before = session.work
            cancelled = true

            exchange.onSearchClose(session)

            assertEquals(before, session.work)
            assertEquals(1, pool.drainSince(0).clauses.size)
            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertEquals(1, fresh.learnedClauseCount)
        }
    }

    @Test
    fun `publication and compaction outcomes should not depend on payload array identity`() {
        fun freshBatch(booleanOnly: Boolean): List<SharedClause> = List(48) { i ->
            val bools = intArrayOf(i * 2, (i * 2) + 3)
            val atoms = if (booleanOnly || i % 2 == 0) LongArray(0)
            else longArrayOf(i.toLong(), 0L, (i + 1).toLong(), 0L)
            SharedClause(bools, atoms, lbd = (i % 4) + 1)
        }

        fun minimumBudget(predicate: (Long) -> Boolean): Long {
            var lo = 0L
            var hi = 65_536L
            assertTrue(predicate(hi))
            while (lo < hi) {
                val mid = lo + (hi - lo) / 2L
                if (predicate(mid)) hi = mid else lo = mid + 1L
            }
            return lo
        }

        val overflow = listOf(sharedPoolTestClause(1_000, lbd = 1))
        for (booleanOnly in listOf(false, true)) {
            fun fullPool() = SharedClausePool(cap = 48, booleanOnly = booleanOnly).also {
                assertEquals(48, it.publish(freshBatch(booleanOnly), origin = 1))
            }
            val compacted = fullPool()
            assertEquals(1, compacted.publish(overflow))
            val compactedKeys = compacted.drainSince(0).clauses.map { it.key }

            val publishCutoff = minimumBudget { budget ->
                SharedClausePool(cap = 64, booleanOnly = booleanOnly)
                    .publish(freshBatch(booleanOnly), origin = 1, maxWork = budget) >= 24
            }
            val expectedPartial = SharedClausePool(cap = 64, booleanOnly = booleanOnly)
            val partialCount = expectedPartial.publish(freshBatch(booleanOnly), origin = 1, maxWork = publishCutoff)
            assertTrue(partialCount in 24 until 48)
            val partialKeys = expectedPartial.drainSince(0).clauses.map { it.key }

            val compactCutoff = minimumBudget { budget -> fullPool().publish(overflow, maxWork = budget) == 1 }
            assertTrue(compactCutoff > 0L)

            repeat(15) {
                val partialPool = SharedClausePool(cap = 64, booleanOnly = booleanOnly)
                assertEquals(
                    partialCount,
                    partialPool.publish(freshBatch(booleanOnly), origin = 1, maxWork = publishCutoff),
                )
                assertEquals(partialKeys, partialPool.drainSince(0).clauses.map { it.key })

                val passPool = fullPool()
                assertEquals(1, passPool.publish(overflow, maxWork = compactCutoff))
                assertEquals(compactedKeys, passPool.drainSince(0).clauses.map { it.key })
                assertEquals(0, fullPool().publish(overflow, maxWork = compactCutoff - 1L))
            }
        }
    }

    @Test
    fun `equal payload array contents should stay within linear publication and compaction budgets`() {
        val count = 256
        val distinct = List(count) { i ->
            SharedClause(intArrayOf(i * 2, i * 2 + 3), longArrayOf(i.toLong(), 0L, 1L, 0L), lbd = (i % 4) + 1)
        }
        val sharedBoolContent = List(count) { i ->
            SharedClause(intArrayOf(0, 2), longArrayOf(i.toLong(), 0L, 1L, 0L), lbd = (i % 4) + 1)
        }
        val sharedAtomContent = List(count) { i ->
            SharedClause(intArrayOf(i * 2, i * 2 + 3), longArrayOf(0L, 0L, 1L, 0L), lbd = (i % 4) + 1)
        }

        fun minimumBudget(predicate: (Long) -> Boolean): Long {
            var lo = 0L
            var hi = 262_144L
            assertTrue(predicate(hi))
            while (lo < hi) {
                val mid = lo + (hi - lo) / 2L
                if (predicate(mid)) hi = mid else lo = mid + 1L
            }
            return lo
        }

        val publishBudget = minimumBudget { budget ->
            SharedClausePool(cap = count).publish(distinct, origin = 1, maxWork = budget) == count
        } * 2L
        val overflow = listOf(sharedPoolTestClause(1_000, lbd = 1))
        val compactBudget = minimumBudget { budget ->
            val pool = SharedClausePool(cap = count)
            pool.publish(distinct, origin = 1)
            pool.publish(overflow, maxWork = budget) == 1
        } * 2L

        for (clustered in listOf(sharedBoolContent, sharedAtomContent)) {
            val pool = SharedClausePool(cap = count)
            assertEquals(count, pool.publish(clustered, origin = 1, maxWork = publishBudget))
            assertEquals(1, pool.publish(overflow, maxWork = compactBudget))
        }
    }

    @Test
    fun `maxExportBoolVars should drop clauses with auxiliary variables while keeping original clauses`() {
        for (native in listOf(false, true)) {
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(
                pool,
                origin = 1,
                skipPermanent = true,
                shareGlobalNogoods = false,
                maxExportBoolVars = 4,
            )
            val session = PropagationSession(problem, nativeSat = native)
            val original = intArrayOf(Lit.make(0, true), Lit.make(3, false))
            val auxiliary = intArrayOf(Lit.make(0, true), Lit.make(4, true))
            val permanent = intArrayOf(Lit.make(1, true), Lit.make(2, true))
            session.addLearnedClause(Clause(original), lbd = 2)
            session.addLearnedClause(Clause(auxiliary), lbd = 2)
            session.addLearnedClause(Clause(permanent), lbd = 1, permanent = true)

            exchange.onSearchEnd(session)

            val drained = pool.drainSince(0).clauses
            assertEquals(listOf(original.toList()), drained.map { it.boolLits.toList() })
        }
    }

    @Test
    fun `maxExportBoolVars should filter global nogoods and preserve integer atom clauses over original booleans`() {
        val problem = Problem(
            4, 1, arrayOf(IntDomain(0, 5)),
            listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))),
        )
        val pool = SharedClausePool()
        val exchange = PoolClauseExchange(pool, origin = 1, shareGlobalNogoods = true, maxExportBoolVars = 2)
        val session = PropagationSession(problem, nativeSat = false)
        val atom = session.boundGeLit(0, 3, true)
        val allowed = intArrayOf(Lit.make(1, false), atom)
        val leaked = intArrayOf(Lit.make(2, true), atom)
        session.addLearnedClause(Clause(allowed), lbd = 2)
        session.addLearnedClause(Clause(leaked), lbd = 2)

        exchange.publishGlobal(session.asSharedClause(intArrayOf(Lit.make(0, true), Lit.make(3, false)), lbd = 2))
        exchange.publishGlobal(session.asSharedClause(intArrayOf(Lit.make(0, true), Lit.make(1, false)), lbd = 2))
        exchange.onSearchEnd(session)

        val drained = pool.drainSince(0).clauses
        assertEquals(2, drained.size)
        assertTrue(drained.all { clause -> clause.boolLits.all { Lit.variable(it) < 2 } })
        assertTrue(drained.any { it.atomQuads.isNotEmpty() })
    }

    @Test
    fun `unit only exchange should skip multi literal clauses and cap imports per session`() {
        for (native in listOf(false, true)) {
            val seed = listOf(Clause(intArrayOf(Lit.make(22, true), Lit.make(23, true))))
            val problem = Problem(24, 0, emptyArray(), seed)
            val pool = SharedClausePool(booleanOnly = true)
            val nonUnits = (0 until 10).map { i ->
                SharedClause(intArrayOf(Lit.make(10 + i, true), Lit.make(11 + i, true)), LongArray(0), lbd = 1)
            }
            val units = (0 until 8).map { i ->
                SharedClause(intArrayOf(Lit.make(i, true)), LongArray(0), lbd = 1)
            }
            pool.publish(nonUnits + units, origin = 2)
            val exchange = PoolClauseExchange(pool, origin = 1, unitsOnly = true, maxSessionImports = 3)

            val session = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(session)
            assertEquals(3, session.learnedClauseCount)
            assertTrue((0 until session.learnedClauseCount).all { session.learnedClauseLiterals(it).size == 1 })

            // Further restarts on the same session respect the per-session cap.
            exchange.onRestart(session)
            assertEquals(3, session.learnedClauseCount)

            // A fresh session resets the cap and still skips non-unit clauses.
            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertEquals(3, fresh.learnedClauseCount)
            assertTrue((0 until fresh.learnedClauseCount).all { fresh.learnedClauseLiterals(it).size == 1 })
        }
    }

    private class PortfolioExchangeFixture(problem: Problem, pool: SharedClausePool) {
        val session = PropagationSession(problem)
        val exchange = PoolClauseExchange(pool)
    }
}
