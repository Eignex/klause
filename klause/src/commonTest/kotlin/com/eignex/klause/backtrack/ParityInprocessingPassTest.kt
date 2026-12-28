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

    @Test
    fun `full rank plain 4 to 6 literal xor system should solve at root without branching`() {
        val problem = parityProblem(
            6,
            xorClauses(0, 1, 2, 3, rhs = 1),
            xorClauses(1, 2, 3, 4, rhs = 0),
            xorClauses(0, 1, 2, 3, 4, rhs = 1),
            xorClauses(0, 1, 2, 3, 4, 5, rhs = 0),
            xorClauses(0, 2, 4, 5, rhs = 1),
            xorClauses(1, 2, 4, 5, rhs = 0),
        )

        for (native in listOf(true, false)) {
            val sat = assertWitness(problem, solve(problem, native))
            assertEquals(0L, sat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `inconsistent plain 4 to 6 literal xor system should prove root unsat without branching`() {
        val problem = parityProblem(
            6,
            xorClauses(0, 1, 2, 3, rhs = 0),
            xorClauses(2, 3, 4, 5, rhs = 0),
            xorClauses(0, 1, 4, 5, rhs = 1),
        )

        for (native in listOf(true, false)) {
            val unsat = assertIs<SolveResult.Unsat>(solve(problem, native))
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `unsubsumed camouflaged wide xor system should prove root unsat without branching`() {
        // Un-subsumed width-4 clauses for 0^1^(2&3)==0 and 4^5^(2&3)==0 combined with 0^1^4^5==1.
        val row01 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val row45 = listOf(
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val problem = parityProblem(6, row01, row45, xorClauses(0, 1, 4, 5, rhs = 1))

        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `subsumed multi gate camouflaged xor system up to width 6 should prove root unsat`() {
        // 0^1^(3&4)==0, 2^(5&6)^(7&8)==0, (3&4)^(5&6)^(7&8)==0, and 0^1^2==1 (GF(2) sum is 0==1).
        val oneCam = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(4, true))),
        )
        val twoCam = listOf(
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false), Lit.make(6, false),
                Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, false), Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, false), Lit.make(6, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(6, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(6, true), Lit.make(8, true))),
        )
        val threeCam = listOf(
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(5, false),
                Lit.make(6, false), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(5, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(5, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(6, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(5, false), Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(5, false), Lit.make(6, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(6, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(5, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(6, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(6, true), Lit.make(7, false), Lit.make(8, false))),
        )
        val problem = parityProblem(9, oneCam, twoCam, threeCam, xorClauses(0, 1, 2, rhs = 1))

        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `camouflaged xor system with forced gate should pin gate inputs at root`() {
        // 0^1^(5&6)==1, 0^1^2==0, and ~2 force (5&6)==1, pinning both 5 and 6 true at root.
        val row01g1 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(6, true))),
        )
        val problem = parityProblem(
            7,
            row01g1,
            xorClauses(0, 1, 2, rhs = 0),
            listOf(Clause(intArrayOf(Lit.make(2, false)))),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(true, session.boolValue(5))
        assertEquals(true, session.boolValue(6))
    }

    @Test
    fun `satisfiable camouflaged xor system should attach pure gaussian parity after eliminating gates`() {
        // Eliminating g1=(5&6) and g2=(7&8) leaves a coupled pure-Boolean parity system over {0,1,3,4,9}.
        val row01g1 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(6, true))),
        )
        val row2g1g2 = listOf(
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, false), Lit.make(6, false),
                Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false), Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false), Lit.make(6, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(6, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(6, true), Lit.make(8, true))),
        )
        val row34g2 = listOf(
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, false), Lit.make(8, true))),
        )
        val problem = parityProblem(
            10,
            row01g1,
            xorClauses(0, 1, 2, rhs = 0),
            row2g1g2,
            row34g2,
            xorClauses(0, 3, 9, rhs = 0),
            listOf(Clause(intArrayOf(Lit.make(2, false)))),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(1, session.explanationState.attachedParities?.size)
    }

    @Test
    fun `satisfiable camouflaged xor system should solve with valid witness across native and legacy engines`() {
        val row01g1 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(5, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(6, true))),
        )
        val row2g1g2 = listOf(
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, false), Lit.make(6, false),
                Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false), Lit.make(6, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false), Lit.make(6, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(6, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(5, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(6, true), Lit.make(8, true))),
        )
        val row34g2 = listOf(
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(7, false), Lit.make(8, false))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, true), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, false), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(4, false), Lit.make(8, true))),
        )
        val problem = parityProblem(
            10,
            row01g1,
            xorClauses(0, 1, 2, rhs = 0),
            row2g1g2,
            row34g2,
            xorClauses(0, 3, 9, rhs = 0),
            listOf(Clause(intArrayOf(Lit.make(2, false)))),
        )

        for (native in listOf(true, false)) {
            assertWitness(problem, solve(problem, native))
        }
    }

    @Test
    fun `partially subsumed multi gate camouflaged xor should recover via subset remainder weakening`() {
        // g1=(1&2), g2=(3&4): partial 0^g1^g2==0 with (2|4|~0) replaced by (~1|2|~3|4|~0), vs 0^g1^g2==1.
        val partialRhs0 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true),
                Lit.make(3, false), Lit.make(4, true))),
        )
        val subsumedRhs1 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(4, true))),
        )
        val problem = parityProblem(5, partialRhs0, subsumedRhs1)

        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `irredundant partially subsumed two gate cover should recover via gate remainder union`() {
        // Irredundant cover of (g1=0, g2=0, 0=1): {1|3|~0, 2|4|~0, 1|~2|~3|4|~0, ~1|2|3|~4|~0}, vs 0^g1^g2==1.
        val irredundantRhs0 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true),
                Lit.make(3, true), Lit.make(4, false))),
        )
        val subsumedRhs1 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(4, true))),
        )
        val problem = parityProblem(5, irredundantRhs0, subsumedRhs1)

        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `non xor and incomplete wide cubes should extract no parity rows`() {
        // Drop one clause from each 4- and 5-literal XOR cube so neither is a valid parity constraint.
        val incomplete4 = xorClauses(0, 1, 2, 3, rhs = 0).drop(1)
        val incomplete4Opp = xorClauses(0, 1, 2, 3, rhs = 1).drop(1)
        val incomplete5 = xorClauses(0, 1, 2, 3, 4, rhs = 0).drop(1)
        val widerThanCap = listOf(
            Clause(IntArray(7) { Lit.make(it, true) }),
            Clause(IntArray(7) { Lit.make(it, false) }),
        )
        val problem = parityProblem(7, incomplete4, incomplete4Opp, incomplete5, widerThanCap)
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(null, session.explanationState.attachedParities)
    }

    @Test
    fun `non xor and incomplete wide cubes should solve with valid witness`() {
        val incomplete4 = xorClauses(0, 1, 2, 3, rhs = 0).drop(1)
        val incomplete4Opp = xorClauses(0, 1, 2, 3, rhs = 1).drop(1)
        val incomplete5 = xorClauses(0, 1, 2, 3, 4, rhs = 0).drop(1)
        val widerThanCap = listOf(
            Clause(IntArray(7) { Lit.make(it, true) }),
            Clause(IntArray(7) { Lit.make(it, false) }),
        )
        val problem = parityProblem(7, incomplete4, incomplete4Opp, incomplete5, widerThanCap)

        assertWitness(problem, solve(problem, native = true))
    }

    @Test
    fun `parityMaxClauseWidth tuning of 3 should skip 4 literal xor cubes`() {
        val problem = parityProblem(
            4,
            xorClauses(0, 1, 2, 3, rhs = 0),
            xorClauses(0, 1, 2, 3, rhs = 1),
        )
        val session3 = PropagationSession(problem, nativeSat = true)
        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxClauseWidth = 3))
            .run(session3, BacktrackParams(randomSeed = 0L), null)
        assertFalse(session3.isUnsatAtRoot)

        val session4 = PropagationSession(problem, nativeSat = true)
        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxClauseWidth = 4))
            .run(session4, BacktrackParams(randomSeed = 0L), null)
        assertTrue(session4.isUnsatAtRoot)
    }

    @Test
    fun `low cooccurrence camouflaged wide xor gate with unrelated clauses should prove root unsat`() {
        // 0^1^(2&3)==0, 4^5^(2&3)==0, and 0^1^4^5==1 with 10 unrelated ternary clauses per polarity on 2 and 3.
        val row01 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val row45 = listOf(
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val noise = ArrayList<Clause>()
        var nextVar = 6
        for (gateVar in listOf(2, 3)) {
            for (pos in listOf(true, false)) {
                repeat(10) {
                    val u = nextVar++
                    val v = nextVar++
                    noise.add(Clause(intArrayOf(Lit.make(gateVar, pos), Lit.make(u, true), Lit.make(v, true))))
                }
            }
        }
        val problem = parityProblem(nextVar, row01, row45, xorClauses(0, 1, 4, 5, rhs = 1), noise)

        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `bounded secondary gate pair batches should recover gate past first batch`() {
        // 22 cyclic width-6 clauses on vars 0..21 produce all 231 pairs (> 204-entry batch at parityMaxBytes=4096),
        // pushing the diluted camouflaged gate (25&26) into a subsequent batch.
        val offsets = intArrayOf(0, 1, 2, 4, 8, 13)
        val batchFill = List(22) { i ->
            val pos = (i and 1) == 0
            Clause(IntArray(6) { k -> Lit.make((i + offsets[k]) % 22, pos) })
        }
        val row2223 = listOf(
            Clause(intArrayOf(Lit.make(22, true), Lit.make(23, true), Lit.make(25, false), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(23, false), Lit.make(25, false), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(23, false), Lit.make(25, true), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(23, false), Lit.make(25, true), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(23, false), Lit.make(25, false), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(23, true), Lit.make(25, true), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(23, true), Lit.make(25, true), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(23, true), Lit.make(25, false), Lit.make(26, true))),
        )
        val row2224 = listOf(
            Clause(intArrayOf(Lit.make(22, true), Lit.make(24, true), Lit.make(25, false), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(24, false), Lit.make(25, false), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(24, false), Lit.make(25, true), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(24, false), Lit.make(25, true), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, true), Lit.make(24, false), Lit.make(25, false), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(24, true), Lit.make(25, true), Lit.make(26, true))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(24, true), Lit.make(25, true), Lit.make(26, false))),
            Clause(intArrayOf(Lit.make(22, false), Lit.make(24, true), Lit.make(25, false), Lit.make(26, true))),
        )
        val dilution = ArrayList<Clause>()
        for (gateVar in listOf(25, 26)) {
            for (pos in listOf(true, false)) {
                for (k in 0 until 9) {
                    dilution.add(
                        Clause(intArrayOf(Lit.make(gateVar, pos), Lit.make(27 + k, true), Lit.make(36 + k, true))),
                    )
                }
            }
        }
        val problem = parityProblem(45, batchFill, row2223, row2224, xorClauses(23, 24, rhs = 1), dilution)
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxBytes = 4_096L))
            .run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `preceding binary clauses should not prevent plain wide xor extraction under tight byte cap`() {
        val precedingBinaries = List(180) { i ->
            Clause(intArrayOf(Lit.make(i * 2, true), Lit.make(i * 2 + 1, true)))
        }
        val problem = parityProblem(
            364,
            precedingBinaries,
            xorClauses(360, 361, 362, 363, rhs = 0),
            xorClauses(360, 361, 362, 363, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxBytes = 16_384L))
            .run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `preceding wide clauses should not prevent trailing camouflaged xor extraction under tight byte cap`() {
        val precedingWide = List(120) { i ->
            val base = i * 4
            Clause(intArrayOf(
                Lit.make(base, true), Lit.make(base + 1, true), Lit.make(base + 2, true), Lit.make(base + 3, true),
            ))
        }
        val row01 = listOf(
            Clause(intArrayOf(Lit.make(480, true), Lit.make(481, true), Lit.make(483, false), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(481, false), Lit.make(483, false), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(481, false), Lit.make(483, true), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(481, false), Lit.make(483, true), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(481, false), Lit.make(483, false), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(481, true), Lit.make(483, true), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(481, true), Lit.make(483, true), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(481, true), Lit.make(483, false), Lit.make(484, true))),
        )
        val row02 = listOf(
            Clause(intArrayOf(Lit.make(480, true), Lit.make(482, true), Lit.make(483, false), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(482, false), Lit.make(483, false), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(482, false), Lit.make(483, true), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(482, false), Lit.make(483, true), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, true), Lit.make(482, false), Lit.make(483, false), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(482, true), Lit.make(483, true), Lit.make(484, true))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(482, true), Lit.make(483, true), Lit.make(484, false))),
            Clause(intArrayOf(Lit.make(480, false), Lit.make(482, true), Lit.make(483, false), Lit.make(484, true))),
        )
        val problem = parityProblem(485, row01, precedingWide, row02, xorClauses(481, 482, rhs = 1))
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxBytes = 16_384L))
            .run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `wide xor cube table should grow past tight parityMaxBytes under work budget`() {
        val cubes = ArrayList<List<Clause>>(38)
        for (i in 0 until 36) {
            val base = i * 4
            cubes.add(xorClauses(base, base + 1, base + 2, base + 3, rhs = 0))
        }
        cubes.add(xorClauses(144, 145, 146, 147, rhs = 0))
        cubes.add(xorClauses(144, 145, 146, 147, rhs = 1))
        val problem = parityProblem(148, *cubes.toTypedArray())
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxBytes = 16_384L))
            .run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `preceding binary clauses should not prevent folded camouflaged xor extraction under tight byte cap`() {
        val precedingBinaries = List(180) { i ->
            Clause(intArrayOf(Lit.make(i * 2, true), Lit.make(i * 2 + 1, true)))
        }
        val row01 = listOf(
            Clause(intArrayOf(Lit.make(360, true), Lit.make(361, true), Lit.make(362, false), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(360, false), Lit.make(361, false), Lit.make(362, false), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(360, true), Lit.make(361, false), Lit.make(362, true), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(360, true), Lit.make(361, false), Lit.make(362, true), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(360, true), Lit.make(361, false), Lit.make(362, false), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(360, false), Lit.make(361, true), Lit.make(362, true), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(360, false), Lit.make(361, true), Lit.make(362, true), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(360, false), Lit.make(361, true), Lit.make(362, false), Lit.make(363, true))),
        )
        val row45 = listOf(
            Clause(intArrayOf(Lit.make(364, true), Lit.make(365, true), Lit.make(362, false), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(364, false), Lit.make(365, false), Lit.make(362, false), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(364, true), Lit.make(365, false), Lit.make(362, true), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(364, true), Lit.make(365, false), Lit.make(362, true), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(364, true), Lit.make(365, false), Lit.make(362, false), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(364, false), Lit.make(365, true), Lit.make(362, true), Lit.make(363, true))),
            Clause(intArrayOf(Lit.make(364, false), Lit.make(365, true), Lit.make(362, true), Lit.make(363, false))),
            Clause(intArrayOf(Lit.make(364, false), Lit.make(365, true), Lit.make(362, false), Lit.make(363, true))),
        )
        val problem = parityProblem(366, precedingBinaries, row01, row45, xorClauses(360, 361, 364, 365, rhs = 1))
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass(BacktrackTuning.DEFAULT.copy(parityMaxBytes = 4_096L))
            .run(session, BacktrackParams(randomSeed = 0L), null)

        assertTrue(session.isUnsatAtRoot)
    }
}
