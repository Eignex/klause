package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.math.abs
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

    private fun solve(problem: BakedProblem, native: Boolean, maxDecisions: Long = Long.MAX_VALUE) =
        BacktrackSolver(problem).solve(
            BacktrackParams(randomSeed = 0L, nativeSat = native, maxDecisions = maxDecisions),
        )

    private fun solveAtRoot(problem: BakedProblem, native: Boolean) = solve(problem, native, maxDecisions = 0L)

    private fun assertWitness(problem: Problem, result: SolveResult): SolveResult.Sat {
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(problem.factors.all { factor ->
            (factor as Clause).literals.any { Lit.evaluate(it, sat.assignment.boolValue(Lit.variable(it))) }
        })
        return sat
    }

    private fun camouflagedXorClauses(terms: List<IntArray>, rhs: Int): List<Clause> {
        val result = ArrayList<Clause>()
        for (bits in 0 until (1 shl terms.size)) {
            if ((bits.countOneBits() and 1) == rhs) continue
            var clauses = listOf(emptyList<Int>())
            for (t in terms.indices) {
                val term = terms[t]
                val bit = (bits ushr t) and 1
                val options: List<List<Int>> = when {
                    term.size == 1 -> listOf(listOf(if (bit == 0) term[0] else Lit.negate(term[0])))
                    bit == 1 -> listOf(listOf(Lit.negate(term[0]), Lit.negate(term[1])))
                    else -> listOf(listOf(term[0]), listOf(term[1]))
                }
                clauses = clauses.flatMap { prefix -> options.map { prefix + it } }
            }
            for (lits in clauses) result.add(Clause(lits.toIntArray()))
        }
        return result
    }

    private fun camouflagedMultiGateUnsatProblem(): BakedProblem {
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        val x2 = intArrayOf(Lit.make(2, true))
        val g1 = intArrayOf(Lit.make(3, true), Lit.make(4, true))
        val g2 = intArrayOf(Lit.make(5, false), Lit.make(6, true))
        val g3 = intArrayOf(Lit.make(7, true), Lit.make(8, false))
        return parityProblem(
            9,
            camouflagedXorClauses(listOf(x0, x1, g1), rhs = 0),
            camouflagedXorClauses(listOf(x2, g2, g3), rhs = 0),
            camouflagedXorClauses(listOf(g1, g2, g3), rhs = 0),
            camouflagedXorClauses(listOf(x0, x1, x2), rhs = 1),
        )
    }

    @Test
    fun `full rank parity system should solve at root without branching`() {
        val problem = parityProblem(4,
            xorClauses(0, 1, 2, rhs = 1), xorClauses(1, 2, 3, rhs = 0),
            xorClauses(0, 2, 3, rhs = 1), xorClauses(0, 1, 3, rhs = 0),
        )
        for (native in listOf(true, false)) assertWitness(problem, solveAtRoot(problem, native))
    }

    @Test
    fun `inconsistent parity system should prove root unsat without branching`() {
        val problem = parityProblem(5,
            xorClauses(0, 1, 2, rhs = 0), xorClauses(0, 1, 3, rhs = 0), xorClauses(2, 3, 4, rhs = 0),
            xorClauses(0, 2, 4, rhs = 0), xorClauses(0, 3, 4, rhs = 1),
        )
        for (native in listOf(true, false)) assertIs<SolveResult.Unsat>(solveAtRoot(problem, native))
    }

    @Test
    fun `embedded parity block above legacy size window should attach compactly`() {
        val offset = 2400
        val factors = ArrayList<Factor>()
        for (i in 0 until 12) factors.addAll(xorClauses(offset + i, offset + i + 1, offset + i + 3, rhs = i and 1))
        for (v in 0 until 20) factors.add(Clause(intArrayOf(Lit.make(v, true), Lit.make(v + 1, false))))
        val problem = Problem(2500, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertEquals(1, session.explanationState.attachedParities?.size)
        assertWitness(problem, BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `wide parity conflict during native search should resolve cleanly through 1UIP`() {
        val free = 66
        val factors = ArrayList<Factor>()
        val vars = 2 * free
        factors.addAll(xorClauses(0, 1, free, rhs = 0))
        for (k in 1 until free - 1) factors.addAll(xorClauses(free + k - 1, k + 1, free + k, rhs = 0))
        val guard = vars
        for (i in 0 until free) factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(i, false))))
        factors.add(Clause(intArrayOf(Lit.make(guard, false), Lit.make(2 * free - 2, true))))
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
        assertFalse(session.isUnsatAtRoot)

        for (c in xorClauses(0, 3, rhs = 0)) session.addLearnedClause(c, 2)
        session.addRootDerivedClause(Clause(intArrayOf(Lit.make(1, true))), 1, 0, false)
        pass.run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `wide root-falsified clauses should charge literal scans against root work budget`() {
        val falsifiedCount = 256
        val factors = ArrayList<Factor>()
        for (v in 0 until falsifiedCount) factors.add(Clause(intArrayOf(Lit.make(v, false))))
        val prefix = IntArray(falsifiedCount) { Lit.make(it, true) }
        for (c in xorClauses(falsifiedCount, falsifiedCount + 1, falsifiedCount + 2, rhs = 0) +
            xorClauses(falsifiedCount, falsifiedCount + 1, falsifiedCount + 2, rhs = 1)
        ) {
            factors.add(Clause(prefix + c.literals))
        }
        val problem = Problem(falsifiedCount + 3, 0, emptyArray(), factors.toTypedArray()).bake()
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 1_200L), null)

        assertFalse(session.isUnsatAtRoot)
    }

    @Test
    fun `incomplete xor cubes should extract no parity rows`() {
        val incomplete = listOf(0, 1).map { rhs -> xorClauses(0, 1, 2, rhs = rhs).drop(1) }
        val session = PropagationSession(parityProblem(3, *incomplete.toTypedArray()), nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(null, session.explanationState.attachedParities)
    }

    @Test
    fun `camouflaged multi gate xor system should prove root unsat without branching`() {
        assertIs<SolveResult.Unsat>(solveAtRoot(camouflagedMultiGateUnsatProblem(), native = true))
    }

    @Test
    fun `irredundant partially subsumed two gate cover should prove root unsat without branching`() {
        fun clause(vararg signed: Int) = Clause(IntArray(signed.size) {
            val s = signed[it]
            Lit.make(abs(s) - 1, s > 0)
        })
        val irredundantTwoGate = listOf(
            clause(-1, -2, -3, -4, -5), clause(1, -2, -3, 4), clause(1, -2, -3, 5),
            clause(1, 2, -4, -5), clause(1, 3, -4, -5), clause(-1, 2, 4), clause(-1, 3, 5),
            clause(-1, 2, -3, -4, 5), clause(-1, -2, 3, 4, -5),
        )
        val g1 = intArrayOf(Lit.make(1, true), Lit.make(2, true))
        val g2 = intArrayOf(Lit.make(3, true), Lit.make(4, true))
        val problem = parityProblem(5, irredundantTwoGate,
            camouflagedXorClauses(listOf(intArrayOf(Lit.make(0, true)), g1, g2), rhs = 1))

        assertIs<SolveResult.Unsat>(solveAtRoot(problem, native = true))
    }

    @Test
    fun `satisfiable camouflaged xor system should derive forced gate pins and binaries with valid witness`() {
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        val g1 = intArrayOf(Lit.make(2, true), Lit.make(3, true))
        val g2 = intArrayOf(Lit.make(4, true), Lit.make(5, true))
        val problem = parityProblem(6,
            camouflagedXorClauses(listOf(x0, x1, g1), rhs = 1),
            camouflagedXorClauses(listOf(x0, x1, g2), rhs = 0),
            xorClauses(0, 1, rhs = 0),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
        assertTrue(session.learnedClauseCount >= 1)
        for (native in listOf(true, false)) {
            val sat = assertWitness(problem, solve(problem, native))
            assertEquals(true, sat.assignment.boolValue(2))
            assertEquals(true, sat.assignment.boolValue(3))
            assertFalse(sat.assignment.boolValue(4) && sat.assignment.boolValue(5))
        }
    }

    @Test
    fun `incomplete camouflaged xor should extract no parity rows and stay satisfiable`() {
        val g1 = intArrayOf(Lit.make(2, true), Lit.make(3, true))
        val problem = parityProblem(4,
            camouflagedXorClauses(listOf(intArrayOf(Lit.make(0, true)), intArrayOf(Lit.make(1, true)), g1), rhs = 0)
                .drop(1),
            xorClauses(0, 1, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(null, session.explanationState.attachedParities)
        assertWitness(problem, solve(problem, native = true))
    }

    @Test
    fun `zero parity model should skip empty cube table extraction scan`() {
        val clauses = (0 until 6).map { i -> Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true))) }
        val session = PropagationSession(Problem(7, 0, emptyArray(), clauses.toTypedArray()).bake(), nativeSat = true)
        val beforeWork = session.work

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.work - beforeWork < PARITY_INITIAL_TABLE_CAPACITY.toLong())
    }

    @Test
    fun `cube table growth should stop without overshooting remaining work budget`() {
        val n = 400
        val clauses = Array<Factor>(n) { i -> Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % n, true))) }
        val session = PropagationSession(Problem(n, 0, emptyArray(), clauses).bake(), nativeSat = true)
        val budgetLimit = 1_500L
        val beforeWork = session.work

        ParityInprocessingPass().run(
            session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = budgetLimit), null,
        )

        assertTrue(session.work - beforeWork <= budgetLimit + 64L)
    }

    @Test
    fun `interrupted initial parity slice should preserve camouflaged recovery for later slice`() {
        val session = PropagationSession(camouflagedMultiGateUnsatProblem(), nativeSat = true)
        val pass = ParityInprocessingPass()

        pass.run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 20L), null)
        assertFalse(session.isUnsatAtRoot)

        pass.run(session, BacktrackParams(randomSeed = 0L), null)
        assertTrue(session.isUnsatAtRoot)
    }
}
