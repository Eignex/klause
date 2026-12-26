package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ParityInprocessingPassTest {

    private fun xorClauses(vararg variables: Int, rhs: Int): List<Clause> =
        (0 until (1 shl variables.size)).filter { (it.countOneBits() and 1) != rhs }.map { bits ->
            Clause(IntArray(variables.size) { Lit.make(variables[it], ((bits ushr it) and 1) == 0) })
        }

    private fun parityProblem(numBoolVars: Int, vararg rows: List<Clause>) =
        Problem(numBoolVars, 0, emptyArray(), rows.flatMap { it }).bake()

    private fun contradictoryTriple() =
        parityProblem(3, xorClauses(0, 1, 2, rhs = 0), xorClauses(0, 1, 2, rhs = 1))

    private fun solve(problem: BakedProblem, native: Boolean) =
        BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = native))

    private fun assertWitness(problem: Problem, result: SolveResult): SolveResult.Sat {
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(problem.factors.all { factor ->
            (factor as Clause).literals.any { Lit.evaluate(it, sat.assignment.boolValue(Lit.variable(it))) }
        })
        return sat
    }

    private fun assertStopsWithoutConflict(problem: Problem, params: BacktrackParams) {
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, params, null)

        assertEquals(false, session.isUnsatAtRoot)
    }

    @Test
    fun `full rank parity system should solve at root without branching`() {
        val problem = parityProblem(4,
            xorClauses(0, 1, 2, rhs = 1),
            xorClauses(1, 2, 3, rhs = 0),
            xorClauses(0, 2, 3, rhs = 1),
            xorClauses(0, 1, 3, rhs = 0),
        )

        for (native in listOf(true, false)) {
            val sat = assertWitness(problem, solve(problem, native))
            assertEquals(0L, sat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `inconsistent parity system should prove root unsat without branching`() {
        val problem = parityProblem(5,
            xorClauses(0, 1, 2, rhs = 0),
            xorClauses(0, 1, 3, rhs = 0),
            xorClauses(2, 3, 4, rhs = 0),
            xorClauses(0, 2, 4, rhs = 0),
            xorClauses(0, 3, 4, rhs = 1),
        )

        for (native in listOf(true, false)) {
            val unsat = assertIs<SolveResult.Unsat>(solve(problem, native))
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    private fun mixedParityProblem(contradictory: Boolean): Problem {
        val n = 24
        val factors = ArrayList<Factor>()
        for (i in 0 until n - 4) {
            factors.addAll(xorClauses(i, i + 1, i + 4, rhs = i and 1))
        }
        factors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        factors.add(Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))))
        if (contradictory) {
            factors.addAll(xorClauses(0, 1, 4, rhs = 1))
        }
        return Problem(n, 0, emptyArray(), factors.toTypedArray())
    }

    @Test
    fun `mixed parity and clause system should attach GaussianXor and find a valid witness`() {
        val problem = mixedParityProblem(contradictory = false).bake()

        for (native in listOf(false, true)) {
            assertWitness(problem, solve(problem, native))
        }
    }

    @Test
    fun `mixed inconsistent parity and clause system should prove unsat`() {
        val problem = mixedParityProblem(contradictory = true).bake()

        for (native in listOf(false, true)) {
            assertIs<SolveResult.Unsat>(solve(problem, native))
        }
    }

    @Test
    fun `embedded parity block above legacy size window should attach compactly`() {
        val totalVars = 2500
        val offset = 2400
        val factors = ArrayList<Factor>()
        for (i in 0 until 12) {
            factors.addAll(xorClauses(offset + i, offset + i + 1, offset + i + 3, rhs = i and 1))
        }
        // Unrelated background clauses keeping variables outside the parity component active.
        for (v in 0 until 20) {
            factors.add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, false))))
        }
        val problem = Problem(totalVars, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertEquals(1, session.explanationState.attachedParities?.size)
        assertWitness(problem, BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `wide parity conflict during native search should resolve cleanly through 1UIP`() {
        // Build a 70-free-variable parity constraint plus an extra clause forcing a conflict
        // whose minimal parity explanation exceeds 64 literals.
        val free = 66
        val factors = ArrayList<Factor>()
        // Chain: p_0 = x_0 ^ x_1, p_k = p_{k-1} ^ x_{k+1} via fresh auxiliaries.
        val vars = 2 * free
        factors.addAll(xorClauses(0, 1, free, rhs = 0))
        for (k in 1 until free - 1) {
            factors.addAll(xorClauses(free + k - 1, k + 1, free + k, rhs = 0))
        }
        val finalParity = free + free - 2
        // Force finalParity = true via a unit clause, and force every x_i = false via implications from a guard.
        val guard = vars
        for (i in 0 until free) {
            factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(i, false))))
        }
        factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(finalParity, true))))
        val problem = Problem(vars + 1, 0, emptyArray(), factors.toTypedArray()).bake()

        val sat = assertWitness(problem, solve(problem, native = true))
        assertEquals(false, sat.assignment.boolValue(guard))
    }

    @Test
    fun `learned binary equivalence should combine with source parity rows at root`() {
        val problem = parityProblem(4, xorClauses(0, 1, 2, rhs = 0), xorClauses(1, 2, 3, rhs = 1))
        val session = PropagationSession(problem, nativeSat = true)
        val pass = ParityInprocessingPass()

        pass.run(session, BacktrackParams(randomSeed = 0L), null)
        assertEquals(1, session.explanationState.attachedParities?.size)
        assertEquals(false, session.isUnsatAtRoot)

        // Add learned equivalence x_0 == x_3 contradicting x_0 ^ x_3 == 1.
        for (c in xorClauses(0, 3, rhs = 0)) session.addLearnedClause(c, 2)
        session.addRootDerivedClause(Clause(intArrayOf(Lit.make(1, true))), 1, 0, false)
        pass.run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `zero root work budget should skip parity recovery without altering session`() {
        assertStopsWithoutConflict(contradictoryTriple(), BacktrackParams(randomSeed = 0L, inprocessingRootWork = 0L))
    }

    @Test
    fun `cancelled parity pass should stop cleanly without altering session`() {
        assertStopsWithoutConflict(contradictoryTriple(),
            BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { true }))
    }

    @Test
    fun `wide root-falsified clauses should charge literal scans against root work budget`() {
        val falsifiedCount = 256
        val factors = ArrayList<Factor>()
        for (v in 0 until falsifiedCount) {
            factors.add(Clause(intArrayOf(Lit.make(v, false))))
        }
        val prefix = IntArray(falsifiedCount) { Lit.make(it, true) }
        val p0 = falsifiedCount
        val p1 = falsifiedCount + 1
        val p2 = falsifiedCount + 2
        for (clause in xorClauses(p0, p1, p2, rhs = 0) + xorClauses(p0, p1, p2, rhs = 1)) {
            factors.add(Clause(prefix + clause.literals))
        }
        val problem = Problem(falsifiedCount + 3, 0, emptyArray(), factors.toTypedArray()).bake()

        assertStopsWithoutConflict(problem, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 1_200L))
    }

    @Test
    fun `explicit finite root work should override parityWorkCap while unlimited uses it`() {
        val problem = contradictoryTriple().bake()
        val zeroCapTuning = BacktrackTuning.DEFAULT.copy(parityWorkCap = 0L)

        val unlimitedSession = PropagationSession(problem)
        ParityInprocessingPass(zeroCapTuning).run(unlimitedSession, BacktrackParams(randomSeed = 0L), null)
        assertFalse(unlimitedSession.isUnsatAtRoot)

        val explicitSession = PropagationSession(problem)
        ParityInprocessingPass(zeroCapTuning).run(
            explicitSession,
            BacktrackParams(randomSeed = 0L, inprocessingRootWork = 10_000L),
            null,
        )
        assertTrue(explicitSession.isUnsatAtRoot)
    }
}
