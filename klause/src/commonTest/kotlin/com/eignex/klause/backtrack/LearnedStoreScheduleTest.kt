package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LearnedStoreScheduleTest {
    @Test
    fun `the store should be reduced after an incumbent in a search that never restarts`() {
        val (problem, objective) = unplacedPigeons(4)
        var incumbent = false
        var restarts = 0
        var sweepsAfterIncumbent = 0

        val result = BacktrackSolver(problem.bake()).minimize(objective, BacktrackParams(randomSeed = 1L,
            nativeSat = false, maxLearnedClauses = 16, onEvent = {
                when (it) {
                    is SearchEvent.Incumbent -> incumbent = true
                    is SearchEvent.Restart -> restarts++
                    is SearchEvent.LearnedDbSweep -> if (incumbent && it.dropped > 0) sweepsAfterIncumbent++
                    else -> Unit
                }
            }))

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(0, restarts)
        assertTrue(sweepsAfterIncumbent > 0)
    }

    @Test
    fun `a rebindable search that withholds exports should still reduce its store under a peer exchange`() {
        val (problem, objective) = unplacedPigeons(4)
        var sweeps = 0
        val params = BacktrackParams(randomSeed = 1L, nativeSat = false, maxLearnedClauses = 2,
            clauseExchange = onSearchStart {}, onEvent = {
                if (it is SearchEvent.LearnedDbSweep && it.dropped > 0) sweeps++
            })

        val result = ResumableMinimize(BacktrackSolver(problem.bake()), objective, params, pausable = false,
            rebindable = true).use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertTrue(sweeps > 0)
    }

    @Test
    fun `a store below its cap should retire idle rows once a conflict interval has passed`() {
        val session = PropagationSession(Problem(5, 0, emptyArray(), arrayOf<Factor>()), nativeSat = false)
        repeat(8) {
            session.addLearnedClause(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true), Lit.make(4, true))), 9)
        }
        val maintenance = LearnedMemoryMaintenance()
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 100, tieredLearnedDb = true)
        maintenance.run(session, params, null, null, 0L)

        maintenance.run(session, params, null, null, 1_000_000L)

        assertTrue(session.activeLearnedClauseCount in 1 until 8)
    }

    @Test
    fun `a clause that is a reason on the trail should survive a reduction`() {
        val session = PropagationSession(Problem(6, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(Lit.make(5, true), Lit.make(4, true))))), nativeSat = false)
        repeat(8) {
            session.addLearnedClause(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true), Lit.make(4, true))), 9)
        }
        val reason = intArrayOf(Lit.make(0, false), Lit.make(1, true))
        session.addLearnedClause(Clause(reason), 9)
        session.pinBool(0, true)

        LearnedMemoryMaintenance().run(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2), null, null, 0L)

        assertEquals(2, session.activeLearnedClauseCount)
        assertTrue(session.isLearnedClause(8))
        assertEquals(reason.toSet(), assertNotNull(session.boolReasonClause(1)).toSet())
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `permanent rows beyond the cap should leave the cap of reducible rows`() {
        val session = PropagationSession(Problem(6, 0, emptyArray(),
            arrayOf(Clause(intArrayOf(Lit.make(5, true), Lit.make(4, true))))), nativeSat = false)
        repeat(4) {
            session.addLearnedClause(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))), 9,
                permanent = true)
        }
        repeat(6) {
            session.addLearnedClause(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true), Lit.make(4, true))), 9)
        }

        LearnedMemoryMaintenance().run(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2), null, null, 0L)

        assertEquals(6, session.activeLearnedClauseCount)
    }

    @Test
    fun `enumeration should report every solution once while the store is reduced`() {
        var sweeps = 0

        val models = BacktrackSolver(permutations(4).bake()).enumerate(BacktrackParams(randomSeed = 1L,
            nativeSat = false, maxLearnedClauses = 4, minHammingDistance = 0, onEvent = {
                if (it is SearchEvent.LearnedDbSweep && it.dropped > 0) sweeps++
            })).toList()

        assertEquals(24, models.size)
        assertEquals(24, models.map { it.bools.toList() }.toSet().size)
        assertTrue(sweeps > 0)
    }

    @Test
    fun `cancellation inside a reduction should end the search indeterminate`() {
        // The proof must outlast the adaptive cancellation cadence after the first reduction.
        val (problem, objective) = unplacedPigeons(6)
        var swept = false

        val result = BacktrackSolver(problem.bake()).minimize(objective, BacktrackParams(randomSeed = 1L,
            nativeSat = false, maxLearnedClauses = 4, learnedMemoryWork = 256L,
            cancellation = ExecutionControl { swept }, onEvent = {
                if (it is SearchEvent.LearnedDbSweep && it.dropped > 0) swept = true
            }))

        assertTrue(swept)
        assertTrue(result !is MinimizeResult.Optimal, "$result")
    }

    // Each pigeon takes one of n holes or pays to stay out. With n + 1 pigeons one stays out, and proving the
    // incumbent optimal refutes the pigeonhole principle.
    private fun unplacedPigeons(n: Int): Pair<Problem, LinearObjective> {
        val pigeons = n + 1
        val factors = ArrayList<Factor>()
        fun x(p: Int, h: Int) = p * n + h
        fun u(p: Int) = pigeons * n + p
        for (p in 0 until pigeons) {
            factors += Linear(IntArray(n + 1) { 1 }, IntArray(n + 1) { if (it < n) x(p, it) else u(p) }, LinearOp.GE, 1)
        }
        for (h in 0 until n) {
            factors += Linear(IntArray(pigeons) { 1 }, IntArray(pigeons) { x(it, h) }, LinearOp.LE, 1)
        }
        val vars = pigeons * n + pigeons
        val costs = LongArray(vars) { if (it >= pigeons * n) 1L else 0L }
        return Problem(0, vars, Array(vars) { IntDomain(0, 1) }, factors.toTypedArray()) to
            LinearObjective(intCoefficients = costs)
    }

    private fun permutations(n: Int): Problem {
        val factors = ArrayList<Factor>()
        fun out(p: Int, h: Int) = Lit.make(p * n + h, false)
        for (p in 0 until n) factors += Clause(IntArray(n) { Lit.make(p * n + it, true) })
        for (a in 0 until n) {
            for (b in 0 until n) {
                for (c in b + 1 until n) {
                    factors += Clause(intArrayOf(out(b, a), out(c, a)))
                    factors += Clause(intArrayOf(out(a, b), out(a, c)))
                }
            }
        }
        return Problem(n * n, 0, emptyArray(), factors.toTypedArray())
    }
}
