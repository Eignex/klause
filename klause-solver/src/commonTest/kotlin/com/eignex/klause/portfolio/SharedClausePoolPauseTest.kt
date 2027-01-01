package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.addLearnedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SharedClausePoolPauseTest {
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

            assertTrue(polls >= 5)
            assertTrue(pool.drainSince(0).clauses.isEmpty())

            allowCancel = false
            exchange.onSearchPause(session)
            assertEquals(count, pool.drainSince(0).clauses.size)
        }
    }
}
