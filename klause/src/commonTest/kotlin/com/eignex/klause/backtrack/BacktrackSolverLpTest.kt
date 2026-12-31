package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BacktrackSolverLpTest : RuntimeInitializedTest() {
    @Test
    fun `root shaving should fix an integer from continuous rows before a satisfaction decision`() {
        val problem = realProblem(
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 3L),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )

        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, variableShaving = true)),
                maxDecisions = 0,
            ),
        )

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(2L, sat.assignment.ints[0])
    }

    @Test
    fun `an LP satisfaction root should retain preparation across a zero work slice`() {
        val problem = realProblem(
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 0L),
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 1L),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val search = BacktrackSolver(problem.bake()).resumableSolve(
            BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.AGGRESSIVE, lpPlan = LpPlan(variableShaving = true)),
            ),
        )

        search.use {
            assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0L))
            assertIs<SolveResult.Unsat>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1_000L))
        }
    }

    @Test
    fun `root Hall cuts should preserve an all-different satisfaction witness`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 2) },
            AllDifferent(intArrayOf(0, 1, 2)),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 1),
        )

        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(
                    lpPlan = LpPlan(
                        bounding = true,
                        cuts = true,
                        gomory = false,
                        mir = false,
                        boundMaxDepth = 0,
                        cutSearchMaxDepth = 0,
                    ),
                ),
            ),
        )

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(3, sat.assignment.ints.toSet().size)
        assertTrue(result.stats.lp.rootPasses.sum > 0.0)
        assertTrue(result.stats.lp.cuts.sum > 0.0)
    }

    @Test
    fun `the relaxation should refute an integer infeasible system`() {
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(unsatisfiableSystem().bake())
                .solve(
                    BacktrackParams(
                        randomSeed = 0L,
                        relaxation = LpBacktrackConfig(lpConfig = LpConfig.AGGRESSIVE),
                        maxDecisions = 200_000L,
                    ),
                ),
        )
    }

    @Test
    fun `satisfaction node LP should learn Farkas clauses and backjump over guarded linear contradictions`() {
        val chain = (0 until 9).map { Clause(intArrayOf(Lit.make(it, true), Lit.make(it + 1, true))) }

        val result = solveGuardedTriangle(chain, secondGuardHolds = false, LinearOp.LE, 150L)

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `satisfaction node LP should refute linear contradictions alongside decoupled Boolean constraints`() {
        val decoupled = Cardinality(IntArray(10) { Lit.make(it, true) }, min = 1, max = 10)

        val result = solveGuardedTriangle(listOf(decoupled), secondGuardHolds = true, LinearOp.GE, 152L)

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `satisfaction node LP should preserve satisfiable witnesses under reified difference rows`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 100) },
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.LE, 0L),
            Linear(longArrayOf(1L, -1L), intArrayOf(1, 2), LinearOp.LE, 0L),
            Linear.reified(Lit.make(0, true), longArrayOf(1L, -1L), intArrayOf(2, 0), LinearOp.LE, -1L),
            Linear.reified(Lit.make(1, true), longArrayOf(1L, -1L), intArrayOf(2, 0), LinearOp.LE, 1L),
            numBoolVars = 2,
        )

        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO),
                maxDecisions = 50L,
            ),
        )

        val sat = assertIs<SolveResult.Sat>(result)
        val x = sat.assignment.ints
        assertTrue(x[0] <= x[1] && x[1] <= x[2])
        assertTrue(sat.assignment.bools[1])
        assertTrue(x[2] - x[0] <= 1L)
    }

    private fun unsatisfiableSystem(): Problem = intProblem(
        arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
        Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3),
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
    )

    private fun solveGuardedTriangle(
        decoupled: List<Factor>,
        secondGuardHolds: Boolean,
        secondOp: LinearOp,
        secondBound: Long,
    ): SolveResult {
        val first = Lit.make(10, true)
        val second = Lit.make(11, true)
        val sum = longArrayOf(1L, 1L, 1L)
        val problem = Problem(
            numBoolVars = 12,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 100) },
            factors = decoupled + listOf<Factor>(
                Clause(intArrayOf(first, Lit.make(11, secondGuardHolds))),
                Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 100L),
                Linear(longArrayOf(1L, 1L), intArrayOf(1, 2), LinearOp.LE, 100L),
                Linear(longArrayOf(1L, 1L), intArrayOf(2, 0), LinearOp.LE, 100L),
                Linear.reified(first, sum, intArrayOf(0, 1, 2), LinearOp.GE, 151L),
                Linear.reified(second, sum, intArrayOf(0, 1, 2), secondOp, secondBound),
            ),
        )
        return BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                randomSeed = 0L,
                variableSelector = InputOrder,
                relaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO),
                maxDecisions = 30L,
            ),
        )
    }
}
