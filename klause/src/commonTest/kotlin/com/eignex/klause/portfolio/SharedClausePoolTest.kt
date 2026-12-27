package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.addLearnedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.boolReasonClause
import com.eignex.klause.propagation.exportGlueClauses
import com.eignex.klause.propagation.twoIntVars
import com.eignex.klause.result.SolveResult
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
    fun `a cooperative pause should publish learned glue clauses without importing off root`() {
        for (native in listOf(false, true)) {
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(session)
            assertIs<PropagationResult.Implied>(session.pinBool(2, true))
            val peer = sharedPoolTestClause(4, 1)
            pool.publish(listOf(peer), origin = 2)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

            exchange.onSearchPause(session)

            val drained = pool.drainSince(0).clauses.map { it.boolLits.toList() }
            assertEquals(listOf(peer.boolLits.toList(), listOf(0, 2)), drained)
            assertEquals(1, session.learnedClauseCount)
        }
    }

    @Test
    fun `a cooperative pause should drain peer use credit without double counting at search end`() {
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
            assertEquals(mapOf((Contribution.Clause to 2) to 1.0), credited)

            credited.clear()
            exchange.onSearchEnd(session)
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertTrue(credited.isEmpty())
        }
    }

    @Test
    fun `a cooperative pause at root should export without importing unsettled peer clauses`() {
        for (native in listOf(false, true)) {
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
            val exchange = PoolClauseExchange(pool, origin = 1)
            val session = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(session)
            val peerUnit = SharedClause(intArrayOf(Lit.make(2, true)), LongArray(0), lbd = 1)
            pool.publish(listOf(peerUnit), origin = 2)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 1)

            exchange.onSearchPause(session)

            assertEquals(1, session.learnedClauseCount)
            assertNull(session.boolValue(2))
            assertEquals(
                listOf(peerUnit.boolLits.toList(), listOf(0, 2)),
                pool.drainSince(0).clauses.map { it.boolLits.toList() },
            )
        }
    }

    @Test
    fun `a cancelled cooperative pause should withhold exchange and peer use credit`() {
        for (native in listOf(false, true)) {
            var cancelled = false
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(booleanOnly = true)
            val tally = ContributionTally()
            val exchange = PoolClauseExchange(pool, origin = 1, tally = tally)
            val session = PropagationSession(problem, nativeSat = native, cancellation = ExecutionControl { cancelled })
            pool.publish(listOf(sharedPoolTestClause(0, 1)), origin = 2)
            exchange.onSearchStart(session)
            session.pinBool(0, false)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 1)
            pool.publish(listOf(sharedPoolTestClause(4, 1)), origin = 2)
            val before = pool.drainSince(0).clauses.size
            cancelled = true

            exchange.onSearchPause(session)

            assertEquals(before, pool.drainSince(0).clauses.size)
            val credited = HashMap<Pair<Contribution, Int>, Double>()
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertTrue(credited.isEmpty())
        }
    }

    @Test
    fun `a resumable slice pause without restart should export sound glue clauses and credit peer uses`() {
        // Guard PHP(5, 4) by selector s = var 0 (so s = true is SAT, while s = false enters PHP(5, 4) conflicts).
        // InputOrder + IndomainMin explores s = false first so slices pause mid-conflict without restarting.
        val selector = 0
        val pigeons = 5
        val holes = 4
        val phpOffset = 1
        val clauses = ArrayList<Clause>()
        for (i in 0 until pigeons) {
            clauses += Clause(
                IntArray(holes + 1) { idx ->
                    if (idx == 0) Lit.make(selector, true) else Lit.make(phpOffset + i * holes + (idx - 1), true)
                },
            )
        }
        var nextVar = phpOffset + pigeons * holes
        val impliedPairs = ArrayList<SharedClause>()
        for (h in 0 until holes) {
            for (i in 0 until pigeons) {
                for (k in i + 1 until pigeons) {
                    val litS = Lit.make(selector, true)
                    val litI = Lit.make(phpOffset + i * holes + h, false)
                    val litK = Lit.make(phpOffset + k * holes + h, false)
                    if (i == 0 && k == 1) {
                        val bridge = nextVar++
                        clauses += Clause(intArrayOf(litS, litI, Lit.make(bridge, true)))
                        clauses += Clause(intArrayOf(litS, Lit.make(bridge, false), litK))
                        impliedPairs += SharedClause(intArrayOf(litS, litI, litK), LongArray(0), lbd = 1)
                    } else {
                        clauses += Clause(intArrayOf(litS, litI, litK))
                    }
                }
            }
        }
        val problem = Problem(nextVar, 0, emptyArray(), clauses).bake()
        val pool = SharedClausePool(booleanOnly = true)
        pool.publish(impliedPairs, origin = 2)
        val initialCursor = pool.drainSince(0).cursor
        val tally = ContributionTally()
        val solver = BacktrackSolver(problem)
        val params = BacktrackParams(
            randomSeed = 1L,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
            lubyRestartBase = null,
            adaptiveRestart = false,
            clauseExchange = PoolClauseExchange(pool, origin = 1, tally = tally),
        )
        val search = solver.resumableSolve(params)
        var exportedOnPause = false
        var creditedOnPause = false
        var verdict: SolveResult? = null
        try {
            repeat(64) {
                verdict = search.runSlice(ExecutionControl.Never, sliceMillis = Long.MAX_VALUE, sliceNodes = 4L)
                if (verdict != null) return@repeat
                if (pool.drainSince(initialCursor).clauses.isNotEmpty()) exportedOnPause = true
                tally.drain { kind, origin, amount ->
                    if (kind == Contribution.Clause && origin == 2 && amount > 0.0) creditedOnPause = true
                }
                if (exportedOnPause && creditedOnPause) return@repeat
            }
            assertTrue(exportedOnPause, "expected slice pause to export learned glue clauses without restarting")
            assertTrue(creditedOnPause, "expected slice pause to drain peer clause use credit without restarting")
            // A fresh peer importing every pause-exported clause must still find a valid SAT witness (s = true).
            val peerResult = assertIs<SolveResult.Sat>(
                solver.solve(
                    BacktrackParams(
                        randomSeed = 2L,
                        clauseExchange = PoolClauseExchange(pool, origin = 3),
                    ),
                ),
            )
            assertTrue(peerResult.assignment.bools[selector])
            while (verdict == null) {
                verdict = search.runSlice(ExecutionControl.Never, sliceMillis = Long.MAX_VALUE, sliceNodes = 256L)
            }
            val resumedResult = assertIs<SolveResult.Sat>(verdict)
            assertTrue(resumedResult.assignment.bools[selector])
        } finally {
            search.close()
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
            val pool = SharedClausePool(cap = 4)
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
        }
    }

    @Test
    fun `suspension should retain the filter while a fresh session starts over`() {
        val retained = 24
        val boolVars = retained * 2 + 1
        val problem = Problem(boolVars, 0, emptyArray(), emptyList())
        val pool = SharedClausePool(cap = 4)
        val exchange = PoolClauseExchange(pool, origin = 1)
        val session = PropagationSession(problem)
        exchange.onSearchStart(session)
        repeat(retained) { i ->
            pool.publish(listOf(sharedPoolTestClause(i * 2, 1)), origin = 2)
            exchange.onRestart(session)
        }
        exchange.onSearchPause(session)
        assertEquals(retained, session.learnedClauseCount)
        session.reseedFrom(com.eignex.klause.solution.Assumptions.None.withBool(boolVars - 1, true))
        exchange.onSearchStart(session)
        assertEquals(retained, session.learnedClauseCount)

        val fresh = PropagationSession(problem)
        exchange.onSearchStart(fresh)

        assertEquals(pool.drainSince(0).clauses.size, fresh.learnedClauseCount)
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
    fun `retiring batches deduplicate fresh repeated clauses in the pool`() {
        for (native in listOf(false, true)) {
            val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool()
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
        }
    }

    @Test
    fun `retiring producers keep fresh learning available for later consumers`() {
        for (native in listOf(false, true)) {
            for (knownCount in listOf(1, 8)) {
                val problem = Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
                val pool = SharedClausePool()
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
            assertTrue(stats.getValue("importWork") >= stats.getValue("translatedLiterals"))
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
            assertEquals(0, nativePbRowCount(consumer))

            exchange.onRestart(consumer)
            assertEquals(1, if (native) nativePbRowCount(consumer) else consumer.learnedClauseCount)

            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertIs<PropagationResult.Implied>(fresh.pinBool(0, false))
            assertEquals(true, fresh.boolValue(1))
            assertEquals(true, fresh.boolValue(2))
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
    fun `repeated cooperative pauses should export incrementally without rescanning prior clauses`() {
        val count = 1_000
        val maxPolls = count * 20
        for (native in listOf(false, true)) {
            val problem = Problem(count + 3, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(cap = count * 2, booleanOnly = true)
            val exchange = PoolClauseExchange(pool, origin = 1)
            var counting = false
            var polls = 0
            val session = PropagationSession(
                problem,
                nativeSat = native,
                cancellation = ExecutionControl { counting && ++polls > maxPolls },
            )
            exchange.onSearchStart(session)

            for (i in 0 until count) {
                session.addLearnedClause(Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true))), lbd = 1)
                counting = true
                exchange.onSearchPause(session)
                counting = false
            }
            counting = true
            repeat(count) { exchange.onSearchPause(session) }
            counting = false
            session.addLearnedClause(Clause(intArrayOf(Lit.make(count, true), Lit.make(count + 1, true))), lbd = 1)
            counting = true
            exchange.onSearchPause(session)
            counting = false

            assertEquals(count + 1, pool.drainSince(0).clauses.size)
        }
    }

    @Test
    fun `cancellation during pause export scan should abort without publishing or advancing cursor`() {
        val count = 500
        for (native in listOf(false, true)) {
            val problem = Problem(count + 2, 0, emptyArray(), listOf(Clause(intArrayOf(0, 1))))
            val pool = SharedClausePool(cap = count * 2, booleanOnly = true)
            val exchange = PoolClauseExchange(pool, origin = 1)
            var polls = 0
            var allowCancel = false
            val session = PropagationSession(
                problem,
                nativeSat = native,
                cancellation = ExecutionControl { allowCancel && ++polls >= 5 },
            )
            exchange.onSearchStart(session)
            for (i in 0 until count) {
                session.addLearnedClause(Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true))), lbd = 1)
            }

            allowCancel = true
            exchange.onSearchPause(session)

            assertEquals(5, polls)
            assertTrue(pool.drainSince(0).clauses.isEmpty())

            allowCancel = false
            exchange.onSearchPause(session)
            assertEquals(count, pool.drainSince(0).clauses.size)
        }
    }

    private fun nativePbRowCount(session: PropagationSession): Int =
        session.explanationState.nativeEngine?.pbRows?.count ?: 0

    private class PortfolioExchangeFixture(problem: Problem, pool: SharedClausePool) {
        val session = PropagationSession(problem)
        val exchange = PoolClauseExchange(pool)
    }
}

internal fun sharedPoolTestClause(id: Int, lbd: Int, len: Int = 2): SharedClause =
    SharedClause(IntArray(len) { (id + it) * 2 }, LongArray(0), lbd = lbd)
