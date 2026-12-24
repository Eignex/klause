package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ParityInprocessingPassTest {

    private fun xor3Clauses(a: Int, b: Int, c: Int, rhs: Int): List<Clause> {
        val out = ArrayList<Clause>(4)
        for (bits in 0 until 8) {
            val va = bits and 1
            val vb = (bits ushr 1) and 1
            val vc = (bits ushr 2) and 1
            if ((va xor vb xor vc) == rhs) continue
            out.add(Clause(intArrayOf(
                Lit.make(a, va == 0),
                Lit.make(b, vb == 0),
                Lit.make(c, vc == 0),
            )))
        }
        return out
    }

    private fun xor2Clauses(a: Int, b: Int, rhs: Int): List<Clause> {
        val out = ArrayList<Clause>(2)
        for (bits in 0 until 4) {
            val va = bits and 1
            val vb = (bits ushr 1) and 1
            if ((va xor vb) == rhs) continue
            out.add(Clause(intArrayOf(
                Lit.make(a, va == 0),
                Lit.make(b, vb == 0),
            )))
        }
        return out
    }

    private fun satisfiesAll(problem: Problem, sample: Sample): Boolean =
        problem.factors.all { factor ->
            val clause = factor as Clause
            clause.literals.any { Lit.evaluate(it, sample.boolValue(Lit.variable(it))) }
        }

    @Test
    fun `full rank parity system should solve at root without branching`() {
        val factors = ArrayList<Factor>()
        factors.addAll(xor3Clauses(0, 1, 2, 1))
        factors.addAll(xor3Clauses(1, 2, 3, 0))
        factors.addAll(xor3Clauses(0, 2, 3, 1))
        factors.addAll(xor3Clauses(0, 1, 3, 0))
        val problem = Problem(4, 0, emptyArray(), factors.toTypedArray()).bake()

        for (native in listOf(true, false)) {
            val result = BacktrackSolver(problem).solve(
                BacktrackParams(randomSeed = 0L, nativeSat = native),
            )
            val sat = assertIs<SolveResult.Sat>(result)
            assertTrue(satisfiesAll(problem, sat.assignment))
            assertEquals(0L, sat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `inconsistent parity system should prove root unsat without branching`() {
        val factors = ArrayList<Factor>()
        factors.addAll(xor3Clauses(0, 1, 2, 0))
        factors.addAll(xor3Clauses(0, 1, 3, 0))
        factors.addAll(xor3Clauses(2, 3, 4, 0))
        factors.addAll(xor3Clauses(0, 2, 4, 0))
        factors.addAll(xor3Clauses(0, 3, 4, 1))
        val problem = Problem(5, 0, emptyArray(), factors.toTypedArray()).bake()

        for (native in listOf(true, false)) {
            val result = BacktrackSolver(problem).solve(
                BacktrackParams(randomSeed = 0L, nativeSat = native),
            )
            val unsat = assertIs<SolveResult.Unsat>(result)
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    private fun mixedParityProblem(contradictory: Boolean): Problem {
        val n = 24
        val factors = ArrayList<Factor>()
        for (i in 0 until n - 4) {
            factors.addAll(xor3Clauses(i, i + 1, i + 4, i and 1))
        }
        factors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        factors.add(Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true))))
        if (contradictory) {
            factors.addAll(xor3Clauses(0, 1, 4, 1))
        }
        return Problem(n, 0, emptyArray(), factors.toTypedArray())
    }

    @Test
    fun `mixed parity and clause system should attach GaussianXor and find a valid witness`() {
        val problem = mixedParityProblem(contradictory = false).bake()

        for (native in listOf(false, true)) {
            val result = BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = native))
            val sat = assertIs<SolveResult.Sat>(result)
            assertTrue(satisfiesAll(problem, sat.assignment))
        }
    }

    @Test
    fun `mixed inconsistent parity and clause system should prove unsat`() {
        val problem = mixedParityProblem(contradictory = true).bake()

        for (native in listOf(false, true)) {
            val result = BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = native))
            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `embedded parity block above legacy size window should attach compactly`() {
        val totalVars = 2500
        val offset = 2400
        val factors = ArrayList<Factor>()
        for (i in 0 until 12) {
            factors.addAll(xor3Clauses(offset + i, offset + i + 1, offset + i + 3, i and 1))
        }
        // Unrelated background clauses keeping variables outside the parity component active.
        for (v in 0 until 20) {
            factors.add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, false))))
        }
        val problem = Problem(totalVars, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertEquals(1, session.attachedParityCount)
        val result = BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L))
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(satisfiesAll(problem, sat.assignment))
    }

    @Test
    fun `wide parity conflict during native search should resolve cleanly through 1UIP`() {
        // Build a 70-free-variable parity constraint plus an extra clause forcing a conflict
        // whose minimal parity explanation exceeds 64 literals.
        val free = 66
        val factors = ArrayList<Factor>()
        // Chain: p_0 = x_0 ^ x_1, p_k = p_{k-1} ^ x_{k+1} via fresh auxiliaries.
        val vars = 2 * free
        factors.addAll(xor3Clauses(0, 1, free, 0))
        for (k in 1 until free - 1) {
            factors.addAll(xor3Clauses(free + k - 1, k + 1, free + k, 0))
        }
        val finalParity = free + free - 2
        // Force finalParity = true via a unit clause, and force every x_i = false via implications from a guard.
        val guard = vars
        for (i in 0 until free) {
            factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(i, false))))
        }
        factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(finalParity, true))))
        val problem = Problem(vars + 1, 0, emptyArray(), factors.toTypedArray()).bake()

        val result = BacktrackSolver(problem).solve(
            BacktrackParams(randomSeed = 0L, nativeSat = true),
        )
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(satisfiesAll(problem, sat.assignment))
        assertEquals(false, sat.assignment.boolValue(guard))
    }

    @Test
    fun `learned binary equivalence should combine with source parity rows at root`() {
        val factors = ArrayList<Factor>()
        factors.addAll(xor3Clauses(0, 1, 2, 0))
        factors.addAll(xor3Clauses(1, 2, 3, 1))
        val problem = Problem(4, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)
        val pass = ParityInprocessingPass()

        pass.run(session, BacktrackParams(randomSeed = 0L), null)
        assertEquals(1, session.attachedParityCount)
        assertEquals(false, session.isUnsatAtRoot)

        // Add learned equivalence x_0 == x_3 contradicting x_0 ^ x_3 == 1.
        for (c in xor2Clauses(0, 3, 0)) session.addLearnedClause(c, 2)
        session.addRootDerivedClause(Clause(intArrayOf(Lit.make(1, true))), 1, 0, false)
        pass.run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `zero root work budget should skip parity recovery without altering session`() {
        val factors = ArrayList<Factor>()
        factors.addAll(xor3Clauses(0, 1, 2, 0))
        factors.addAll(xor3Clauses(0, 1, 2, 1))
        val problem = Problem(3, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 0L), null)

        assertEquals(false, session.isUnsatAtRoot)
    }

    @Test
    fun `cancelled parity pass should stop cleanly without altering session`() {
        val factors = ArrayList<Factor>()
        factors.addAll(xor3Clauses(0, 1, 2, 0))
        factors.addAll(xor3Clauses(0, 1, 2, 1))
        val problem = Problem(3, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(
            session,
            BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { true }),
            null,
        )

        assertEquals(false, session.isUnsatAtRoot)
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
        for (clause in xor3Clauses(p0, p1, p2, 0) + xor3Clauses(p0, p1, p2, 1)) {
            factors.add(Clause(prefix + clause.literals))
        }
        val problem = Problem(falsifiedCount + 3, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 1_200L), null)

        assertEquals(false, session.isUnsatAtRoot)
    }
}
