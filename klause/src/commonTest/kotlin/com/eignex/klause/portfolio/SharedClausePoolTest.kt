package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.addLearnedClause
import com.eignex.klause.propagation.twoIntVars
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SharedClausePoolTest {
    @Test
    fun `Boolean pools retain the same clauses with smaller private indexes`() {
        val clauses = (0 until 8).map { sharedPoolTestClause(it * 4, 1) }
        val generic = SharedClausePool()
        val booleans = SharedClausePool(booleanOnly = true)
        generic.publish(clauses, origin = 2)
        booleans.publish(clauses, origin = 2)

        val genericMemory = generic.memory()
        val booleanMemory = booleans.memory()

        assertEquals(generic.drainSince(0).clauses, booleans.drainSince(0).clauses)
        assertContentEquals(generic.drainSince(0).origins, booleans.drainSince(0).origins)
        assertEquals(genericMemory.getValue("poolPayloadBytes"), booleanMemory.getValue("poolPayloadBytes"))
        assertEquals(genericMemory.getValue("poolPayloadOwnerCapacityBytes"),
            booleanMemory.getValue("poolPayloadOwnerCapacityBytes") * 2L)
        assertTrue(booleanMemory.getValue("poolPrivateIndexBytes") < genericMemory.getValue("poolPrivateIndexBytes"))
        assertTrue(booleanMemory.getValue("poolOwnedBytes") < genericMemory.getValue("poolOwnedBytes"))
    }

    @Test
    fun `Boolean pools decline atom payloads before retaining capacity`() {
        val pool = SharedClausePool(booleanOnly = true)
        val atoms = SharedClause(IntArray(0), longArrayOf(0, 0, 3, 0), 1)

        val published = pool.publish(listOf(atoms))

        assertEquals(0, published)
        assertTrue(pool.drainSince(0).clauses.isEmpty())
        assertEquals(0L, pool.memory().getValue("poolOwnedBytes"))
        assertEquals(1L, pool.memory().getValue("poolDeclined"))
    }

    @Test
    fun `repeated glue export should suppress payload construction without losing later learning`() {
        for (native in listOf(false, true)) {
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
            exchange.onSearchStart(session)
            val first = pool.drainSince(0)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1)

            exchange.onSearchEnd(session)

            assertEquals(1L, meter.snapshot().clauses.getValue("exportDuplicates"))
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
    fun `a widened pool filter should let the default exchange export past the glue bounds`() {
        val problem = twoIntVars()
        val pool = SharedClausePool(shareMaxLbd = 9, shareMaxLen = 10)
        val producer = PoolClauseExchange(pool)
        val consumer = PoolClauseExchange(pool)

        val src = PropagationSession(problem)
        src.addLearnedClause(Clause(intArrayOf(src.boundGeLit(0, 3, true), src.boundLeLit(1, 2, true))), lbd = 9)
        producer.onRestart(src)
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
    fun `a cooperative pause should withhold learned clause publication`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool)
            val session = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(session)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

            exchange.onSearchPause(session)

            assertTrue(pool.drainSince(0).clauses.isEmpty())
        }
    }

    @Test
    fun `a cooperative pause should retain peer use credit until search end`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(booleanOnly = true)
            val tally = ContributionTally()
            val exchange = PoolClauseExchange(pool, origin = 1, tally = tally)
            val session = PropagationSession(problem, nativeSat = native)
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.pinBool(0, false)
            val credited = HashMap<Pair<Contribution, Int>, Double>()

            exchange.onSearchPause(session)
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertTrue(credited.isEmpty())
            exchange.onSearchEnd(session)
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }

            assertEquals(mapOf((Contribution.Clause to 2) to 1.0), credited)
        }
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
            val pool = SharedClausePool(cap = 4, measureMemory = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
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
            assertTrue(meter.snapshot().channels.getValue(SharingChannel.Clauses).duplicates > 0)
            assertTrue(meter.snapshot().clauses.getValue("poolCompactions") > 1)
        }
    }

    @Test
    fun `suspension should retain the filter while a fresh session releases its capacity`() {
        val retained = 24
        val boolVars = retained * 2 + 1
        // Watch arrays, learned payloads and fixed columns bound repeated owner-identity scans.
        val ownerBound = boolVars * 4L + retained * 8L + 128L
        val sampleWork = ownerBound * ownerBound * 4L
        val problem = Problem(boolVars, 0, emptyArray(), emptyList())
        val pool = SharedClausePool(cap = 4, measureMemory = true, memorySampleWork = sampleWork)
        val meter = SharingMeter()
        val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
        val session = PropagationSession(problem)
        exchange.onSearchStart(session)
        repeat(retained) { i ->
            pool.publish(listOf(sharedPoolTestClause(i * 2, 1)), origin = 2)
            exchange.onRestart(session)
        }
        exchange.onSearchPause(session)
        val suspended = meter.snapshot().clauses
        assertEquals(1L, suspended.getValue("memorySampleComplete"),
            "work=${suspended["memorySampleWork"]}/$sampleWork scratch=${suspended["memorySampleScratchEntries"]}/4096")
        assertEquals(24L, suspended.getValue("seenKeys"))
        assertEquals(24L, suspended.getValue("learnedObjects"))
        assertTrue(suspended.getValue("seenKeys") > suspended.getValue("poolClauses"))
        val count = session.learnedClauseCount
        session.reseedFrom(com.eignex.klause.solution.Assumptions.None.withBool(boolVars - 1, true))
        exchange.onSearchStart(session)
        assertEquals(count, session.learnedClauseCount)
        assertEquals(suspended.getValue("seenCapacityBytes"), meter.snapshot().clauses.getValue("seenCapacityBytes"))

        val fresh = PropagationSession(problem)
        exchange.onSearchStart(fresh)

        assertEquals(pool.drainSince(0).clauses.size, fresh.learnedClauseCount)
        assertTrue(meter.snapshot().clauses.getValue("seenCapacityBytes") < suspended.getValue("seenCapacityBytes"))
        assertEquals(suspended.getValue("seenCapacityBytes"),
            meter.snapshot().clauses.getValue("peakSeenCapacityBytes"))
    }

    @Test
    fun `a preparation pause should preserve exports before the first search start`() {
        val problem = Problem(4, 0, emptyArray(), emptyList())
        val pool = SharedClausePool()
        val exchange = PoolClauseExchange(pool)
        val session = PropagationSession(problem)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
        exchange.onSearchEnd(session)

        exchange.onSearchStart(session)

        assertEquals(1, session.learnedClauseCount)
        assertEquals(1, pool.drainSince(0).clauses.size)
    }

    @Test
    fun `closing after terminal learning publishes without allocating a retiring filter`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(measureMemory = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            exchange.onSearchStart(session)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

            exchange.onSearchClose(session)

            val stats = meter.snapshot().clauses
            assertEquals(pool.memory().getValue("poolOwnedBytes"), stats.getValue("poolOwnedBytes"))
            assertTrue(stats.getValue("poolPrivateIndexBytes") > 0L)
            assertEquals(1, pool.drainSince(0).clauses.size)
            assertEquals(0L, stats.getValue("peakSeenCapacityBytes"))
            assertEquals(0L, stats.getValue("seenCapacityBytes"))
            assertEquals(1L, stats.getValue("memorySampleStale"))
            assertEquals(0L, stats.getValue("memorySampleComplete"))
            assertEquals(0L, stats.getValue("memorySampleWork"))
            assertTrue("ownedPrimitiveBytes" !in stats)
        }
    }

    @Test
    fun `retiring batches deduplicate fresh repeated clauses in the pool`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(measureMemory = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            exchange.onSearchStart(session)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)
            session.addLearnedClause(Clause(intArrayOf(2, 0)), 2)
            assertEquals(2, session.learnedClauseCount)

            exchange.onSearchClose(session)

            val shared = pool.drainSince(0).clauses.single()
            assertContentEquals(intArrayOf(0, 2), shared.boolLits)
            assertEquals(1, shared.lbd)
            assertEquals(1L, meter.snapshot().channels.getValue(SharingChannel.Clauses).exported)
            assertEquals(0L, meter.snapshot().clauses.getValue("peakSeenCapacityBytes"))
        }
    }

    @Test
    fun `retiring producers keep fresh learning available for later consumers`() {
        for (native in listOf(false, true)) {
            for (knownCount in listOf(1, 8)) {
                val problem = Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
                val pool = SharedClausePool(measureMemory = true)
                pool.publish((0 until knownCount).map { sharedPoolTestClause(it, 1) }, origin = 7)
                val meter = SharingMeter()
                val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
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
                assertEquals(1L, meter.snapshot().clauses.getValue("exportDuplicates"))
                assertEquals(if (knownCount == 1) 2L else 8L, meter.snapshot().clauses.getValue("peakSeenKeys"))
                assertEquals(144L, meter.snapshot().clauses.getValue("peakSeenCapacityBytes"))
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
            val pool = SharedClausePool(cap = 1, measureMemory = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            exchange.onSearchStart(session)
            for (literals in listOf(intArrayOf(0, 2), intArrayOf(2, 0), intArrayOf(4, 6), intArrayOf(0, 2))) {
                session.addLearnedClause(Clause(literals), 1)
            }

            exchange.onSearchClose(session)

            assertContentEquals(intArrayOf(4, 6), pool.drainSince(0).clauses.single().boolLits)
            assertEquals(2L, meter.snapshot().channels.getValue(SharingChannel.Clauses).exported)
            assertTrue(meter.snapshot().clauses.getValue("peakSeenCapacityBytes") > 0L)
        }
    }

    @Test
    fun `byte limited retirement retains funded private admission`() {
        val problem = Problem(4, 0, emptyArray(), emptyList())
        val pool = SharedClausePool(softLimitBytes = 65536L, measureMemory = true)
        val meter = SharingMeter()
        val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
        val session = PropagationSession(problem)
        exchange.onSearchStart(session)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

        exchange.onSearchClose(session)

        assertEquals(1, pool.drainSince(0).clauses.size)
        assertTrue(meter.snapshot().clauses.getValue("peakSeenCapacityBytes") > 0L)
        assertEquals(0L, meter.snapshot().clauses.getValue("seenCapacityBytes"))
    }

    @Test
    fun `unfunded terminal publication does not allocate a private filter`() {
        val problem = Problem(4, 0, emptyArray(), emptyList())
        val pool = SharedClausePool(reclamationWork = 0L, measureMemory = true)
        val meter = SharingMeter()
        val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
        val session = PropagationSession(problem)
        exchange.onSearchStart(session)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

        exchange.onSearchClose(session)

        assertTrue(pool.drainSince(0).clauses.isEmpty())
        assertEquals(1L, meter.snapshot().clauses.getValue("poolReclamationDeferred"))
        assertEquals(0L, meter.snapshot().clauses.getValue("peakSeenCapacityBytes"))
    }

    @Test
    fun `shared consumption should retain accounted reasons through native compaction`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(measureMemory = true, booleanOnly = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.pinBool(0, false)
            assertEquals(true, session.boolValue(1))
            session.forgetLearnedClauses { _, _ -> false }

            exchange.onSearchEnd(session)

            val stats = meter.snapshot().clauses
            assertEquals(1, session.learnedClauseCount)
            assertEquals(1L, stats.getValue("uses"))
            assertEquals(1L, stats.getValue("retainedConsumedPeerImports"))
            assertTrue(stats.getValue("reasonPayloadBytes") >= 4L)
            assertTrue(stats.getValue("importWork") >= stats.getValue("translatedLiterals"))
            assertEquals(1L, stats.getValue("reasonProtectedObjects"))
        }
    }

    @Test
    fun `cancelled close releases the filter without observing or exporting the store`() {
        for (native in listOf(false, true)) {
            var cancelled = false
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(measureMemory = true)
            val meter = SharingMeter()
            val exchange = PoolClauseExchange(pool, origin = 1, meter = meter)
            val session = PropagationSession(problem, nativeSat = native, cancellation = ExecutionControl { cancelled })
            assertEquals(native, session.usesNativeSat)
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1)
            val before = session.work
            cancelled = true

            exchange.onSearchClose(session)

            val stats = meter.snapshot().clauses
            assertEquals(before, session.work)
            assertEquals(0L, stats.getValue("seenCapacityBytes"))
            assertEquals(1L, stats.getValue("memorySampleStale"))
            assertEquals(0L, stats.getValue("memorySampleComplete"))
            assertEquals(0L, stats.getValue("memorySampleWork"))
            assertEquals(1, pool.drainSince(0).clauses.size)
            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertEquals(1, fresh.learnedClauseCount)
            assertEquals(1L, meter.snapshot().clauses.getValue("memorySampleComplete"))
        }
    }

    @Test
    fun `partial samples remove fields from the previous complete sample`() {
        val problem = Problem(4, 0, emptyArray(), emptyList())
        var cancelled = false
        val pool = SharedClausePool(measureMemory = true)
        val meter = SharingMeter()
        val exchange = PoolClauseExchange(pool, meter = meter)
        val session = PropagationSession(problem, cancellation = ExecutionControl { cancelled })
        exchange.onSearchStart(session)
        assertEquals(1L, meter.snapshot().clauses.getValue("memorySampleComplete"))
        cancelled = true

        exchange.onSearchEnd(session)

        val stats = meter.snapshot().clauses
        assertEquals(1L, stats.getValue("memorySamplePartial"))
        assertEquals(0L, stats.getValue("memorySampleComplete"))
        assertTrue("learnedPayloadBytes" !in stats)
        assertTrue("peakLearnedPayloadBytes" in stats)
    }

    @Test
    fun `short learned PB rows should share across arms and credit peer uses`() {
        for (native in listOf(false, true)) {
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(5, true), Lit.make(5, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val tally = ContributionTally()
            val producerExchange = PoolClauseExchange(pool, origin = 1, tally = tally)
            val consumerExchange = PoolClauseExchange(pool, origin = 2, tally = tally)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertEquals(native, producer.usesNativeSat)
            // 2·x0 + 2·x1 + x2 >= 3 (limit = 2): falsifying either x0 or x1 forces the other two.
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(2L, 2L, 1L),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3L,
                    lbd = 2,
                ),
            )

            producerExchange.onSearchEnd(producer)
            val consumer = PropagationSession(problem, nativeSat = native, pbLearning = false)
            consumerExchange.onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))
            assertEquals(true, consumer.boolValue(1))
            assertEquals(true, consumer.boolValue(2))

            consumer.popToLevel(0)
            assertIs<PropagationResult.Implied>(consumer.pinBool(1, false))
            assertEquals(true, consumer.boolValue(0))
            assertEquals(true, consumer.boolValue(2))

            consumerExchange.onSearchEnd(consumer)
            val credited = HashMap<Pair<Contribution, Int>, Double>()
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertEquals(mapOf((Contribution.Clause to 1) to 1.0), credited)
        }
    }

    @Test
    fun `wide learned PB rows should share across both lanes`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    arrayOf(scale * bigIntOf(2), scale * bigIntOf(2), scale),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    scale * bigIntOf(3),
                    lbd = 2,
                ),
            )

            PoolClauseExchange(pool, origin = 1).onSearchEnd(producer)
            val consumer = PropagationSession(problem, nativeSat = native, pbLearning = false)
            PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))

            assertEquals(true, consumer.boolValue(1))
            assertEquals(true, consumer.boolValue(2))
        }
    }

    @Test
    fun `long learned PB rows should export a weakened clausal projection when the heaviest prefix suffices`() {
        for (native in listOf(false, true)) {
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(7, true), Lit.make(7, false)))))
            val pool = SharedClausePool(shareMaxLbd = 6, shareMaxLen = 4, booleanOnly = true)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            // 5·x0 + 4·x1 + x2 + x3 + x4 + x5 >= 7 (total = 13, limit = 6, len = 6 > 4):
            // heaviest prefix 5 + 4 = 9 > 6 implies (x0 ∨ x1).
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(5L, 4L, 1L, 1L, 1L, 1L),
                    intArrayOf(
                        Lit.make(0, true), Lit.make(1, true), Lit.make(2, true),
                        Lit.make(3, true), Lit.make(4, true), Lit.make(5, true),
                    ),
                    degree = 7L,
                    lbd = 3,
                ),
            )
            // Uniform long row x0 + x1 + x2 + x3 + x4 + x5 >= 1 (limit = 5): no 4-literal prefix exceeds 5.
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(1L, 1L, 1L, 1L, 1L, 1L),
                    intArrayOf(
                        Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                        Lit.make(3, false), Lit.make(4, false), Lit.make(5, false),
                    ),
                    degree = 1L,
                    lbd = 3,
                ),
            )

            PoolClauseExchange(pool, origin = 1).onSearchEnd(producer)
            val drained = pool.drainSince(0).clauses
            assertEquals(1, drained.size)
            assertNull(drained.single().pb)
            assertEquals(setOf(Lit.make(0, true), Lit.make(1, true)), drained.single().boolLits.toSet())

            val consumer = PropagationSession(problem, nativeSat = native)
            PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))
            assertEquals(true, consumer.boolValue(1))
        }
    }

    @Test
    fun `PB sharing keys should be order independent and distinct from clauses over the same literals`() {
        val clause = SharedClause(intArrayOf(0, 2, 4), LongArray(0), lbd = 2)
        val pbA = SharedClause.compactPb(intArrayOf(0, 2, 4), longArrayOf(2L, 1L, 1L), degree = 2L, lbd = 2)
        val pbReordered = SharedClause.compactPb(intArrayOf(4, 0, 2), longArrayOf(1L, 2L, 1L), degree = 2L, lbd = 2)
        val pbHigherDegree = SharedClause.compactPb(intArrayOf(0, 2, 4), longArrayOf(2L, 1L, 1L), degree = 3L, lbd = 2)

        assertEquals(pbA.key, pbReordered.key)
        assertNotEquals(clause.key, pbA.key)
        assertNotEquals(pbA.key, pbHigherDegree.key)

        val pool = SharedClausePool(booleanOnly = true)
        assertEquals(3, pool.publish(listOf(clause, pbA, pbReordered, pbHigherDegree)))

        val wideLits = IntArray(32) { it * 2 }
        val wideClause = SharedClause(wideLits, LongArray(0), lbd = 2)
        val widePb = SharedClause.compactPb(wideLits, LongArray(32) { 2L }, degree = 4L, lbd = 2)
        assertEquals(1, SharedClausePool(softLimitBytes = 320L, booleanOnly = true).publish(listOf(wideClause)))
        assertEquals(0, SharedClausePool(softLimitBytes = 320L, booleanOnly = true).publish(listOf(widePb)))
        assertEquals(1, SharedClausePool(softLimitBytes = 1024L, booleanOnly = true).publish(listOf(widePb)))
    }

    @Test
    fun `conditioned exchanges should withhold permanent learned PB rows`() {
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val exchange = PoolClauseExchange(pool).conditioned()
            val session = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(
                    longArrayOf(2L, 2L, 1L),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3L,
                    lbd = 1,
                    permanent = true,
                ),
            )

            exchange.onSearchStart(session)

            assertTrue(pool.drainSince(0).clauses.isEmpty())
        }
    }

    @Test
    fun `interrupted wide PB import should flag cancellation and defer the row`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val widePb = SharedClause.exactPb(
            intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
            arrayOf(scale * bigIntOf(2), scale * bigIntOf(2), scale),
            scale * bigIntOf(3),
            lbd = 2,
        )
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            pool.publish(listOf(widePb), origin = 1)
            val exchange = PoolClauseExchange(pool, origin = 2)
            val consumer = PropagationSession(problem, nativeSat = native)
            consumer.withWorkLimit(0L) {
                exchange.onRestart(consumer)
            }
            assertTrue(consumer.fixpointCancelled)
            assertEquals(0, consumer.learnedClauseCount)
            assertEquals(0, consumer.learnedNativePbRowCount)

            exchange.onRestart(consumer)
            assertEquals(1, if (native) consumer.learnedNativePbRowCount else consumer.learnedClauseCount)

            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertIs<PropagationResult.Implied>(fresh.pinBool(0, false))
            assertEquals(true, fresh.boolValue(1))
            assertEquals(true, fresh.boolValue(2))
        }
    }

    @Test
    fun `publication and reclamation outcomes should not depend on payload array identity`() {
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

        for (booleanOnly in listOf(false, true)) {
            for (softLimitBytes in listOf(null, 8192L)) {
                val fullPool = SharedClausePool(cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly)
                assertEquals(48, fullPool.publish(freshBatch(booleanOnly), origin = 1))
                assertEquals(SharedClausePool.ReclamationStatus.RECLAIMED, fullPool.reclaim().status)
                val fullReclaimedKeys = fullPool.drainSince(0).clauses.map { it.key }

                val publishCutoff = minimumBudget { budget ->
                    SharedClausePool(cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly)
                        .publish(freshBatch(booleanOnly), origin = 1, maxWork = budget) >= 24
                }
                val expectedPartial = SharedClausePool(
                    cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly,
                )
                val partialCount = expectedPartial.publish(freshBatch(booleanOnly), origin = 1, maxWork = publishCutoff)
                assertTrue(partialCount in 24 until 48)
                val partialKeys = expectedPartial.drainSince(0).clauses.map { it.key }

                val reclaimCutoff = minimumBudget { budget ->
                    val pool = SharedClausePool(cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly)
                    pool.publish(freshBatch(booleanOnly), origin = 1)
                    pool.reclaim(maxWork = budget).status == SharedClausePool.ReclamationStatus.RECLAIMED
                }
                assertTrue(reclaimCutoff > 0L)

                repeat(15) {
                    val partialPool = SharedClausePool(
                        cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly,
                    )
                    assertEquals(
                        partialCount,
                        partialPool.publish(freshBatch(booleanOnly), origin = 1, maxWork = publishCutoff),
                    )
                    assertEquals(partialKeys, partialPool.drainSince(0).clauses.map { it.key })

                    val passPool = SharedClausePool(
                        cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly,
                    )
                    assertEquals(48, passPool.publish(freshBatch(booleanOnly), origin = 1))
                    assertEquals(
                        SharedClausePool.ReclamationStatus.RECLAIMED,
                        passPool.reclaim(maxWork = reclaimCutoff).status,
                    )
                    assertEquals(fullReclaimedKeys, passPool.drainSince(0).clauses.map { it.key })

                    val deferPool = SharedClausePool(
                        cap = 64, softLimitBytes = softLimitBytes, booleanOnly = booleanOnly,
                    )
                    assertEquals(48, deferPool.publish(freshBatch(booleanOnly), origin = 1))
                    assertEquals(
                        SharedClausePool.ReclamationStatus.DEFERRED,
                        deferPool.reclaim(maxWork = reclaimCutoff - 1L).status,
                    )
                }
            }
        }
    }

    @Test
    fun `equal payload array contents should stay within linear publication and reclamation budgets`() {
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
            SharedClausePool(cap = 512).publish(distinct, origin = 1, maxWork = budget) == count
        } * 2L
        val reclaimBudget = minimumBudget { budget ->
            val pool = SharedClausePool(cap = 512)
            pool.publish(distinct, origin = 1)
            pool.reclaim(maxWork = budget).status == SharedClausePool.ReclamationStatus.RECLAIMED
        } * 2L

        for (clustered in listOf(sharedBoolContent, sharedAtomContent)) {
            val pool = SharedClausePool(cap = 512)
            assertEquals(count, pool.publish(clustered, origin = 1, maxWork = publishBudget))
            assertEquals(
                SharedClausePool.ReclamationStatus.RECLAIMED,
                pool.reclaim(maxWork = reclaimBudget).status,
            )
        }
    }

    private class PortfolioExchangeFixture(problem: Problem, pool: SharedClausePool) {
        val session = PropagationSession(problem)
        val exchange = PoolClauseExchange(pool)
    }
}

internal fun sharedPoolTestClause(id: Int, lbd: Int, len: Int = 2): SharedClause =
    SharedClause(IntArray(len) { (id + it) * 2 }, LongArray(0), lbd = lbd)
