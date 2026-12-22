package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.ClauseTier
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ClauseDbTest {

    @Test
    fun `tiny cleanup grants should share the active worker polling cadence`() {
        val session = PropagationSession(chainProblem().bake(), nativeSat = true)
        repeat(4000) { session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9) }
        var polls = 0
        val cancellation = ExecutionControl {
            polls++
            false
        }.bindStopControl()
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 128, tieredLearnedDb = false,
            learnedMemoryWork = 256L, learnedMemoryScratchBytes = 64L, cancellation = cancellation)

        repeat(128) { forgetIfOverCap(session, params) }

        assertTrue(session.nativeCapTraversalVisits > 0L)
        assertTrue(polls <= 512, "128 tiny cleanup attempts read the full token $polls times")
    }

    @Test
    fun `selected retirement during reservation should finish only the pending tier epoch`() {
        val session = PropagationSession(chainProblem().bake(), nativeSat = true)
        repeat(200) { session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 6) }
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 32, tieredLearnedDb = true,
            learnedMemoryWork = 4096L)
        forgetIfOverCap(session, params)
        assertTrue(session.nativeCapWindowPending)
        assertEquals(200, session.activeLearnedClauseCount)
        val capture = session.queueLearnedRetirement(199, session.learnedRetirementGeneration,
            256L, 256L, 1024L) { false }
        session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 256L, 256L) { false }
        session.advanceLearnedRetirements(256L, 256L, { false }, publicationPending = false)

        repeat(64) {
            if (session.nativeCapWindowPending) {
                val before = session.work
                forgetIfOverCap(session, params)
                assertTrue(session.work - before <= 4096L)
            }
        }

        assertFalse(session.nativeCapWindowPending)
        assertEquals(199, session.activeLearnedClauseCount)
        assertTrue((0 until 199).all { session.learnedClauseTier(it) == ClauseTier.LOCAL })
    }

    @Test
    fun `cap selection and physical cleanup should share one work grant`() {
        for (native in listOf(false, true)) {
            for (tiered in listOf(false, true)) {
                val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                for (lbd in listOf(9, 8, 7, 1)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
                val before = session.work

                forgetIfOverCap(session, BacktrackParams(
                    randomSeed = 0L,
                    maxLearnedClauses = 2, tieredLearnedDb = tiered,
                    learnedMemoryWork = 128L,
                ))

                assertTrue(session.work - before <= 128L)
            }
        }
    }

    @Test
    fun `retired slots should not consume full cap survivor quotas`() {
        for (native in listOf(false, true)) {
            for (tiered in listOf(false, true)) {
                val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                for (lbd in listOf(3, 7, 8, 9, 10)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
                val capture = session.queueLearnedRetirement(0, session.learnedRetirementGeneration,
                    256L, 256L, 1024L) { false }
                session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 256L, 256L) { false }
                session.advanceLearnedRetirements(256L, 256L, { false }, publicationPending = false)

                forgetIfOverCap(session, BacktrackParams(
                    randomSeed = 0L,
                    maxLearnedClauses = 3, tieredLearnedDb = tiered,
                ))

                assertEquals(listOf(7, 8, 9), List(session.learnedClauseCount) { session.learnedClauseLbd(it) })
            }
        }
    }

    @Test
    fun `full cap sweep events should count only newly retired rows`() {
        for (native in listOf(false, true)) {
            for (tiered in listOf(false, true)) {
                val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                for (lbd in listOf(3, 7, 8, 9, 10)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
                val capture = session.queueLearnedRetirement(0, session.learnedRetirementGeneration,
                    256L, 256L, 1024L) { false }
                session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 256L, 256L) { false }
                session.advanceLearnedRetirements(256L, 256L, { false }, publicationPending = false)
                val events = ArrayList<SearchEvent>()

                forgetIfOverCap(session, BacktrackParams(
                    randomSeed = 0L,
                    maxLearnedClauses = 3, tieredLearnedDb = tiered,
                    onEvent = { events.add(it) },
                ))

                assertEquals(listOf<SearchEvent>(SearchEvent.LearnedDbSweep(kept = 3, dropped = 1)), events)
            }
        }
    }

    @Test
    fun `retired slot cleanup should preserve tier policy below the active limit`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            for (lbd in listOf(3, 7, 8, 9)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
            val capture = session.queueLearnedRetirement(0, session.learnedRetirementGeneration,
                256L, 256L, 1024L) { false }
            session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 256L, 256L) { false }
            session.advanceLearnedRetirements(256L, 256L, { false }, publicationPending = false)
            forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 3, tieredLearnedDb = true))

            assertEquals(List(3) { ClauseTier.UNSET },
                List(session.learnedClauseCount) { session.learnedClauseTier(it) })
        }
    }

    @Test
    fun `learned clauses renumbered by a root compaction should reach the same fixpoint`() {
        val session = PropagationSession(Problem(8, 0, emptyArray(), arrayOf<Factor>()), nativeSat = false)
        retiredJunk(session)
        for (v in 0 until 4) session.addLearnedClause(Clause(intArrayOf(Lit.make(v, false), Lit.make(v + 1, true))), 2)
        session.pinBool(0, true)
        val before = List(8) { session.boolValue(it) }
        session.popLast()

        forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 8, learnedMemoryWork = 8L))
        session.pinBool(0, true)

        assertEquals(session.activeLearnedClauseCount, session.learnedClauseCount)
        assertEquals(before, List(8) { session.boolValue(it) })
    }

    @Test
    fun `clauses renumbered by a root compaction should keep propagating after a later retirement`() {
        val session = PropagationSession(Problem(8, 0, emptyArray(), arrayOf<Factor>()), nativeSat = false)
        retiredJunk(session)
        for (v in 0 until 4) session.addLearnedClause(Clause(intArrayOf(Lit.make(v, false), Lit.make(v + 1, true))), 2)
        forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 8, learnedMemoryWork = 8L))

        retiredJunk(session, count = 1)
        session.pinBool(0, true)

        assertEquals(true, session.boolValue(4))
    }

    @Test
    fun `a root literal should keep its learned reason across a compaction that renumbers it`() {
        val session = PropagationSession(Problem(8, 0, emptyArray(), arrayOf<Factor>()), nativeSat = false)
        retiredJunk(session)
        session.addLearnedClause(Clause(intArrayOf(Lit.make(0, true))), 1)
        val reason = intArrayOf(Lit.make(0, false), Lit.make(1, true))
        session.addLearnedClause(Clause(reason), 2)

        forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 8, learnedMemoryWork = 8L))

        assertEquals(session.activeLearnedClauseCount, session.learnedClauseCount)
        assertEquals(true, session.boolValue(1))
        assertEquals(reason.toSet(), assertNotNull(session.boolReasonClause(1)).toSet())
    }

    @Test
    fun `retired slot cleanup should respect the containing work grant`() {
        for (native in listOf(false, true)) {
            for (grant in listOf(0L, 1L, 10L)) {
                val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                assertEquals(native, session.usesNativeSat)
                for (lbd in listOf(3, 7, 8, 9)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
                val capture = session.queueLearnedRetirement(0, session.learnedRetirementGeneration,
                    256L, 256L, 1024L) { false }
                session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 256L, 256L) { false }
                session.advanceLearnedRetirements(256L, 256L, { false }, publicationPending = false)
                val before = session.work

                forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 3, tieredLearnedDb = true,
                    learnedMemoryWork = grant))

                assertEquals(4, session.learnedClauseCount)
                assertTrue(session.work - before <= grant)
            }
        }
    }

    @Test
    fun `appended permanent clauses should reduce a pending native cap quota`() {
        val session = PropagationSession(chainProblem().bake(), nativeSat = true)
        for (lbd in listOf(9, 8, 7)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2, learnedMemoryWork = 64L)
        forgetIfOverCap(session, params)

        session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9, permanent = true)
        repeat(32) { forgetIfOverCap(session, params) }

        assertEquals(2, session.activeLearnedClauseCount)
        assertTrue(session.isLearnedClause(2))
        assertTrue(session.isLearnedClause(3))
    }

    @Test
    fun `compaction should invalidate pending cap handles`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = native)
            for (lbd in listOf(9, 8, 7)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
            val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2, learnedMemoryWork = 64L)
            forgetIfOverCap(session, params)

            session.forgetLearnedClauses { index, _ -> index != 0 }
            session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 6)
            repeat(32) { forgetIfOverCap(session, params) }

            assertFalse(session.isLearnedClause(0))
            assertTrue(session.isLearnedClause(1))
            assertTrue(session.isLearnedClause(2))
        }
    }

    @Test
    fun `new clauses should join an unfinished ranked window`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = native)
            for (lbd in listOf(9, 8, 7)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
            val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2, learnedMemoryWork = 64L)
            forgetIfOverCap(session, params)

            session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 6)
            repeat(32) { forgetIfOverCap(session, params) }

            assertEquals(2, session.activeLearnedClauseCount)
            assertTrue(session.isLearnedClause(2))
            assertTrue(session.isLearnedClause(3))
        }
    }

    @Test
    fun `ranking should preserve protected survivors beside the heap`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = native)
            for (lbd in listOf(1, 9, 2, 8, 7, 6)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
            val params = BacktrackParams(
                randomSeed = 0L,
                maxLearnedClauses = 3, tieredLearnedDb = true, learnedMemoryWork = 64L,
            )

            repeat(64) { forgetIfOverCap(session, params) }

            assertEquals(3, session.activeLearnedClauseCount)
            for (index in listOf(0, 2, 5)) assertTrue(session.isLearnedClause(index))
        }
    }

    @Test
    fun `general caps should retire locals beside a production permanent floor`() {
        for (cap in listOf(4_000, 20_000)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = false)
            repeat(cap) { session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9, permanent = true) }
            session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9)
            val before = session.work

            forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 0, tieredLearnedDb = true))

            assertEquals(cap, session.activeLearnedClauseCount)
            assertEquals(1L, session.learnedLifecycle()["learningClauseRetired"])
            assertTrue(session.work - before <= 65_536L)
        }
    }

    @Test
    fun `pending publication should preserve native cap candidates`() {
        val session = PropagationSession(chainProblem().bake(), nativeSat = true)
        session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9, permanent = true)
        repeat(9) { session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9) }
        val before = session.work

        forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 1, learnedMemoryWork = 100L),
            protectedPublication = true)

        assertEquals(10, session.activeLearnedClauseCount)
        assertEquals(before, session.work)
    }

    @Test
    fun `unavailable cap preparation preserves clauses and tier policy`() {
        for (native in listOf(false, true)) {
            for (tiered in listOf(false, true)) {
                for (mode in listOf("work", "scratch", "cancelled", "scan")) {
                    val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                    repeat(9) { session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), 9) }
                    val before = session.work
                    val tiers = List(9) { session.learnedClauseTier(it) }
                    val events = ArrayList<SearchEvent>()
                    val params = BacktrackParams(
                        randomSeed = 0L,
                        maxLearnedClauses = 1,
                        tieredLearnedDb = tiered,
                        learnedMemoryWork = if (mode == "work") 0L else 10_000L,
                        learnedMemoryScratchBytes = if (mode == "scratch") 0L else 10_000L,
                        cancellation = ExecutionControl {
                            mode == "cancelled" || (mode == "scan" && session.work - before >= 4L)
                        },
                        onEvent = { events.add(it) },
                    )

                    forgetIfOverCap(session, params)

                    assertEquals(9, session.learnedClauseCount)
                    assertEquals(tiers, List(9) { session.learnedClauseTier(it) })
                    assertTrue(events.isEmpty())
                    assertTrue(session.work - before <= 4L)
                }
            }
        }
    }

    @Test
    fun `bounded cap selection preserves lower LBD and glue priority`() {
        for (native in listOf(false, true)) {
            for (tiered in listOf(false, true)) {
                val session = PropagationSession(chainProblem().bake(), nativeSat = native)
                for (lbd in listOf(9, 8, 7, 1)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)

                forgetIfOverCap(session, BacktrackParams(
                    randomSeed = 0L,
                    maxLearnedClauses = 2, tieredLearnedDb = tiered,
                ))

                assertEquals(listOf(7, 1), List(session.learnedClauseCount) { session.learnedClauseLbd(it) })
            }
        }
    }

    @Test
    fun `a demoted mid tier survives until the following reduction`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(chainProblem().bake(), nativeSat = native)
            for (lbd in listOf(5, 6, 7, 8)) session.addLearnedClause(Clause(intArrayOf(1, 3, 4)), lbd)
            val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 1, tieredLearnedDb = true)

            forgetIfOverCap(session, params)

            assertEquals(listOf(5, 6), List(session.learnedClauseCount) { session.learnedClauseLbd(it) })
            forgetIfOverCap(session, params)
            assertEquals(5, session.learnedClauseLbd(0))
            assertEquals(1, session.learnedClauseCount)
        }
    }

    // Learned clauses over the last three variables, retired, so they outnumber the live rows added after them.
    private fun retiredJunk(session: PropagationSession, count: Int = 8) {
        val first = session.learnedClauseCount
        repeat(count) {
            session.addLearnedClause(Clause(intArrayOf(Lit.make(5, true), Lit.make(6, true), Lit.make(7, true))), 9)
        }
        for (index in first until first + count) {
            val capture = session.queueLearnedRetirement(index, session.learnedRetirementGeneration,
                65_536L, 65_536L, 65_536L) { false }
            session.authorizeLearnedRetirement(assertNotNull(capture.handle), true, 65_536L, 65_536L) { false }
            session.advanceLearnedRetirements(65_536L, 65_536L, { false }, publicationPending = false)
        }
    }

    // Implication chain a -> b -> c, so a learned (!a | !b | c) vivifies to (!a | c): probing a=true
    // propagates b and c, falsifying !b (dropped) and satisfying c (prefix proven implied).
    private fun chainProblem(): Problem = Problem(
        numBoolVars = 3,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
        ),
    )

    private fun vivifiedLiterals(nativeSat: Boolean): Set<Int> {
        val baked = chainProblem().bake()
        val session = PropagationSession(baked, nativeSat = nativeSat)
        assertEquals(nativeSat, session.usesNativeSat)
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            lbd = 3,
        )
        vivify(session, BacktrackParams(randomSeed = 0L, vivification = true, vivifyBatch = 8), 0)
        assertEquals(1, session.learnedClauseCount)
        return session.learnedClauseLiterals(0).toSet()
    }

    @Test
    fun `vivify should strengthen a learned clause on the general lane`() {
        assertEquals(setOf(Lit.make(0, false), Lit.make(2, true)), vivifiedLiterals(nativeSat = false))
    }

    @Test
    fun `a vivified import should keep the arm it was imported from`() {
        val session = PropagationSession(chainProblem().bake())
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            lbd = 3,
            origin = 2,
        )

        vivify(session, BacktrackParams(randomSeed = 0L, vivification = true, vivifyBatch = 8), 0)

        assertEquals(2, session.learnedClauseLiterals(0).size)
        assertEquals(2, session.learnedClauseOrigin(0))
    }

    @Test
    fun `a vivified clause should inherit its parent's LBD`() {
        val baked = chainProblem().bake()
        val session = PropagationSession(baked)
        session.addLearnedClause(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            lbd = 1,
        )
        vivify(session, BacktrackParams(randomSeed = 0L, vivification = true, vivifyBatch = 8), 0)
        assertEquals(2, session.learnedClauseLiterals(0).size)
        assertEquals(1, session.learnedClauseLbd(0))
    }
}
