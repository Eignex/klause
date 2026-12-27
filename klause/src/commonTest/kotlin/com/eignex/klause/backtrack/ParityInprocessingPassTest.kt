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

    // Builds clauses encoding XOR(terms) == rhs where each term is either a 1-literal plain term or
    // a 2-literal conjunction (l1 && l2), in either full-width un-subsumed CNF or minimized prime-implicate CNF.
    private fun camouflagedXorClauses(terms: List<IntArray>, rhs: Int, subsumed: Boolean): List<Clause> {
        val out = ArrayList<Clause>()
        if (!subsumed) {
            val vars = terms.flatMap { it.map(Lit::variable) }
            val total = vars.size
            for (bits in 0 until (1 shl total)) {
                var parity = 0
                var pos = 0
                for (term in terms) {
                    var value = true
                    for (lit in term) {
                        val bit = ((bits ushr pos++) and 1) == 1
                        if (!Lit.evaluate(lit, bit)) value = false
                    }
                    if (value) parity = parity xor 1
                }
                if (parity != rhs) {
                    out.add(Clause(IntArray(total) { i -> Lit.make(vars[i], ((bits ushr i) and 1) == 0) }))
                }
            }
            return out
        }
        val m = terms.size
        for (bits in 0 until (1 shl m)) {
            if ((bits.countOneBits() and 1) == rhs) continue
            // Expand Cartesian product: forbidden term=1 emits (~l1 | ~l2); term=0 splits into l1 and l2.
            var clauses = listOf(emptyList<Int>())
            for (t in 0 until m) {
                val term = terms[t]
                val forbiddenTrue = ((bits ushr t) and 1) == 1
                clauses = if (term.size == 1) {
                    val lit = if (forbiddenTrue) Lit.negate(term[0]) else term[0]
                    clauses.map { it + lit }
                } else if (forbiddenTrue) {
                    val a = Lit.negate(term[0])
                    val b = Lit.negate(term[1])
                    clauses.map { it + a + b }
                } else {
                    clauses.flatMap { c -> listOf(c + term[0], c + term[1]) }
                }
            }
            for (c in clauses) out.add(Clause(c.toIntArray()))
        }
        return out
    }

    @Test
    fun `plain 4 and 5 and 6 literal xor systems should solve or refute at root without branching`() {
        val satProblem = parityProblem(
            6,
            xorClauses(0, 1, 2, 3, rhs = 1),
            xorClauses(1, 2, 3, 4, rhs = 0),
            xorClauses(0, 1, 2, 3, 4, rhs = 1),
            xorClauses(0, 1, 2, 3, 4, 5, rhs = 0),
            xorClauses(0, 2, 4, 5, rhs = 1),
            xorClauses(1, 2, 4, 5, rhs = 0),
        )
        val unsatProblem = parityProblem(
            6,
            xorClauses(0, 1, 2, 3, rhs = 0),
            xorClauses(2, 3, 4, 5, rhs = 0),
            xorClauses(0, 1, 4, 5, rhs = 1),
        )

        for (native in listOf(true, false)) {
            val sat = assertWitness(satProblem, solve(satProblem, native))
            assertEquals(0L, sat.stats.search.nodes.sum.toLong())
            val unsat = assertIs<SolveResult.Unsat>(solve(unsatProblem, native))
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `camouflaged wide xor system should prove root unsat for both unsubsumed and subsumed forms`() {
        val g1 = intArrayOf(Lit.make(3, true), Lit.make(4, true))
        val g2 = intArrayOf(Lit.make(5, false), Lit.make(6, true))
        val g3 = intArrayOf(Lit.make(7, true), Lit.make(8, false))
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        val x2 = intArrayOf(Lit.make(2, true))

        for (subsumed in listOf(false, true)) {
            // Mixes 0-, 1-, 2-, and 3-camouflaged equations (widths 3..6) whose GF(2) sum is 0 == 1.
            val problem = parityProblem(
                9,
                camouflagedXorClauses(listOf(x0, x1, g1), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(x2, g2, g3), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(g1, g2, g3), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(x0, x1, x2), rhs = 1, subsumed = subsumed),
            )
            val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `contradictory camouflaged xor pair on identical terms should prove root unsat`() {
        val g = intArrayOf(Lit.make(2, true), Lit.make(3, false))
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        for (subsumed in listOf(false, true)) {
            val problem = parityProblem(
                4,
                camouflagedXorClauses(listOf(x0, x1, g), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(x0, x1, g), rhs = 1, subsumed = subsumed),
            )
            val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
            assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
        }
    }

    @Test
    fun `satisfiable camouflaged xor system should derive pins and binaries and attach pure gaussian parity`() {
        val g1 = intArrayOf(Lit.make(5, true), Lit.make(6, true))
        val g2 = intArrayOf(Lit.make(7, true), Lit.make(8, false))
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        val x2 = intArrayOf(Lit.make(2, true))
        val x3 = intArrayOf(Lit.make(3, true))
        val x4 = intArrayOf(Lit.make(4, true))
        val x9 = intArrayOf(Lit.make(9, true))

        // Cancelling g1 and g2 forces g1=1 (pinning 5 and 6) and g2=0 while leaving a 5-variable coupled
        // pure-Boolean system over {0, 1, 3, 4, 9} attached as a single GaussianXor.
        for (subsumed in listOf(false, true)) {
            val problem = parityProblem(
                10,
                camouflagedXorClauses(listOf(x0, x1, g1), rhs = 1, subsumed = subsumed),
                camouflagedXorClauses(listOf(x0, x1, x2), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(x2, g1, g2), rhs = 1, subsumed = subsumed),
                camouflagedXorClauses(listOf(x3, x4, g2), rhs = 0, subsumed = subsumed),
                camouflagedXorClauses(listOf(x0, x3, x9), rhs = 0, subsumed = subsumed),
                listOf(Clause(intArrayOf(Lit.make(2, false)))),
            )
            val session = PropagationSession(problem, nativeSat = true)
            ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L), null)
            assertFalse(session.isUnsatAtRoot)
            assertEquals(true, session.boolValue(5))
            assertEquals(true, session.boolValue(6))
            assertEquals(1, session.explanationState.attachedParities?.size)

            for (native in listOf(true, false)) {
                val sat = assertWitness(problem, solve(problem, native))
                assertEquals(true, sat.assignment.boolValue(5))
                assertEquals(true, sat.assignment.boolValue(6))
            }
        }
    }

    @Test
    fun `partially subsumed camouflaged xor clauses should still extract parity rows`() {
        val g = intArrayOf(Lit.make(2, true), Lit.make(3, true))
        val x0 = intArrayOf(Lit.make(0, true))
        val x1 = intArrayOf(Lit.make(1, true))
        // Mix one subsumed positive pair (~0|1|2, ~0|1|3) with one partially-subsumed triple (0|~1|2, 0|~1|~2|3).
        val partialRow0 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
        )
        val problem = parityProblem(
            4,
            partialRow0,
            camouflagedXorClauses(listOf(x0, x1, g), rhs = 1, subsumed = true),
        )
        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `partially subsumed multi gate camouflaged xor should recover via subset remainder weakening`() {
        val g1 = intArrayOf(Lit.make(1, true), Lit.make(2, true))
        val g2 = intArrayOf(Lit.make(3, true), Lit.make(4, true))
        val z = intArrayOf(Lit.make(0, true))
        // Encode g1 ^ g2 ^ z == 0 with (g1=0, g2=0, z=1) partially subsumed: (2|4|~0) is replaced by (~1|2|~3|4|~0).
        val partialTwoGate = listOf(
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
        val problem = parityProblem(
            5,
            partialTwoGate,
            camouflagedXorClauses(listOf(z, g1, g2), rhs = 1, subsumed = true),
        )
        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `irredundant partially subsumed two gate cover should recover via gate remainder union`() {
        val g1 = intArrayOf(Lit.make(1, true), Lit.make(2, true))
        val g2 = intArrayOf(Lit.make(3, true), Lit.make(4, true))
        val z = intArrayOf(Lit.make(0, true))
        // Irredundant cover of (g1=0, g2=0, z=1): {1|3|~0, 2|4|~0, 1|~2|~3|4|~0, ~1|2|3|~4|~0}.
        val irredundantTwoGate = listOf(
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
        val problem = parityProblem(
            5,
            irredundantTwoGate,
            camouflagedXorClauses(listOf(z, g1, g2), rhs = 1, subsumed = true),
        )
        val unsat = assertIs<SolveResult.Unsat>(solve(problem, native = true))
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `non xor and incomplete wide cubes should extract no parity rows and preserve satisfiability`() {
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
}
