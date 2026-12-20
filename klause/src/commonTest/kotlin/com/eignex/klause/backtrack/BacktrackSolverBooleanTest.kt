package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BacktrackSolverBooleanTest : RuntimeInitializedTest() {
    private fun cnf(numVars: Int, clauses: List<IntArray>): Problem = Problem(
        numBoolVars = numVars,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = clauses.map<IntArray, Factor> { Clause(it) }.toTypedArray(),
    )

    private fun nativeParams(seed: Long) = BacktrackParams(randomSeed = seed, nativeSat = true)

    private fun satisfiesClauses(clauses: List<IntArray>, model: BooleanArray): Boolean =
        clauses.all { clause -> clause.any { lit -> model[Lit.variable(lit)] == Lit.isPositive(lit) } }

    @Test
    fun `native lane should return a satisfying witness`() {
        val clauses = listOf(
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
            intArrayOf(Lit.make(1, false), Lit.make(2, true)),
        )
        val sat = assertIs<SolveResult.Sat>(BacktrackSolver(cnf(3, clauses).bake()).solve(nativeParams(0L)))
        assertTrue(
            satisfiesClauses(clauses, sat.assignment.bools),
            "witness ${sat.assignment.bools.toList()} must satisfy",
        )
    }

    @Test
    fun `native lane should prove UNSAT on a contradiction`() {
        val clauses = listOf(
            intArrayOf(Lit.make(0, true)),
            intArrayOf(Lit.make(0, false)),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(cnf(1, clauses).bake()).solve(nativeParams(0L)))
    }

    private fun atLeast(vars: Int, min: Int): Factor =
        Cardinality(IntArray(vars) { Lit.make(it, true) }, min = min, max = vars)

    @Test
    fun `pure-Boolean minimize should prove the optimum with positive weights`() {
        val p = Problem(4, 0, emptyArray(), arrayOf(atLeast(4, min = 2)))
        val obj = LinearObjective(boolWeights = longArrayOf(3, 1, 1, 1))
        val r = BacktrackSolver(p.bake()).minimize(obj, BacktrackParams(randomSeed = 1L))
        val opt = assertIs<MinimizeResult.Optimal>(r)
        assertEquals(2.0, opt.objective)
    }

    @Test
    fun `pure-Boolean minimize should prove the optimum with negative weights`() {
        val p = Problem(
            3,
            0,
            emptyArray(),
            arrayOf(Cardinality(IntArray(3) { Lit.make(it, true) }, min = 0, max = 1)),
        )
        val obj = LinearObjective(boolWeights = longArrayOf(-1, -1, -1))
        val r = BacktrackSolver(p.bake()).minimize(obj, BacktrackParams(randomSeed = 1L))
        val opt = assertIs<MinimizeResult.Optimal>(r)
        assertEquals(-1.0, opt.objective)
    }

    private fun pbParams(seed: Long) = BacktrackParams(randomSeed = seed, pbLearning = true)

    private fun pbHolds(pb: PseudoBoolean, model: BooleanArray): Boolean {
        var sum = 0L
        for (i in pb.literals.indices) {
            val lit = pb.literals[i]
            if (model[Lit.variable(lit)] == Lit.isPositive(lit)) sum += pb.weights[i]
        }
        return when (pb.op) {
            PbOp.GE -> sum >= pb.bound
            PbOp.LE -> sum <= pb.bound
            PbOp.EQ -> sum == pb.bound
        }
    }

    private fun clauseHolds(c: Clause, model: BooleanArray): Boolean =
        c.literals.any { model[Lit.variable(it)] == Lit.isPositive(it) }

    private fun satisfies(factors: List<Factor>, model: BooleanArray): Boolean = factors.all {
        when (it) {
            is PseudoBoolean -> pbHolds(it, model)
            is Clause -> clauseHolds(it, model)
            else -> true
        }
    }

    @Test
    fun `pb learning should prove the same UNSAT as clause learning`() {
        val factors = listOf<Factor>(
            PseudoBoolean(
                longArrayOf(3, 3, 3),
                intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                PbOp.GE,
                4,
            ),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.LE, 1),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(0, true), Lit.make(2, true)), PbOp.LE, 1),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(1, true), Lit.make(2, true)), PbOp.LE, 1),
        )
        val problem = Problem(3, 0, emptyArray(), factors.toTypedArray())
        assertIs<SolveResult.Unsat>(BacktrackSolver(problem.bake()).solve(pbParams(0L)))
    }

    @Test
    fun `pb learning should return a satisfying witness`() {
        val factors = listOf<Factor>(
            PseudoBoolean(
                longArrayOf(2, 1, 1),
                intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                PbOp.GE,
                2,
            ),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(1, false), Lit.make(2, false)), PbOp.GE, 1),
        )
        val problem = Problem(3, 0, emptyArray(), factors.toTypedArray())
        val sat = assertIs<SolveResult.Sat>(BacktrackSolver(problem.bake()).solve(pbParams(0L)))
        assertTrue(satisfies(factors, sat.assignment.bools), "witness ${sat.assignment.bools.toList()} must satisfy")
    }

    @Test
    fun `pb learning should stay sound under aggressive forgetting`() {
        fun lits(vararg pairs: Pair<Int, Boolean>) =
            pairs.map { (v, pos) -> Lit.make(v, pos) }.toIntArray()

        val satFactors = listOf<Factor>(
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to true, 1 to true, 2 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to false, 3 to true, 4 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(1 to true, 3 to true, 5 to true), PbOp.LE, 3),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(2 to true, 3 to true, 4 to true), PbOp.LE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(0 to true, 3 to true, 5 to false), PbOp.GE, 1),
        )
        val unsatFactors = listOf<Factor>(
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to true, 1 to true, 2 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2), lits(0 to false, 3 to true, 4 to true), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(1 to true, 3 to true, 5 to true), PbOp.LE, 2),
            PseudoBoolean(longArrayOf(2, 2, 1), lits(2 to true, 4 to true, 5 to false), PbOp.LE, 2),
        )
        val forget = BacktrackParams(
            randomSeed = 5L,
            pbLearning = true,
            maxLearnedClauses = 3,
            lubyRestartBase = 8L,
        )
        for ((name, factors, expectSat) in listOf(
            Triple("sat", satFactors, true),
            Triple("unsat", unsatFactors, false),
        )) {
            val problem = { Problem(6, 0, emptyArray(), factors.toTypedArray()) }
            val pb = BacktrackSolver(problem().bake()).solve(forget)
            val cl = BacktrackSolver(problem().bake()).solve(forget.copy(pbLearning = false))
            assertEquals(expectSat, pb is SolveResult.Sat, "pb verdict wrong on $name")
            assertEquals(expectSat, cl is SolveResult.Sat, "clause verdict wrong on $name")
            if (pb is SolveResult.Sat) {
                assertTrue(satisfies(factors, pb.assignment.bools), "PB witness invalid under forgetting on $name")
            }
        }
    }
}
