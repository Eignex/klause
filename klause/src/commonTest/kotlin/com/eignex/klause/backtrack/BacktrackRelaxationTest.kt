package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class BacktrackRelaxationTest {
    @Test
    fun `standalone backtrack should prove discrete optimality without a relaxation provider`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
            factors = arrayOf(
                Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.GE, 4L),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val solver = BacktrackSolver(problem.bake(), LpSolveContext.Production, relaxation = null)
        val result = assertIs<MinimizeResult.Optimal>(solver.minimize(objective))
        assertEquals(8.0, result.objective)
        assertEquals(4L, result.sample.intValue(0))
        assertEquals(0L, result.sample.intValue(1))
    }

    @Test
    fun `standalone backtrack should solve scheduling makespan without a relaxation provider`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(0L, 10L),
                IntDomain(0L, 10L),
                IntDomain(0L, 10L),
                IntDomain(0L, 10L),
            ),
            factors = arrayOf(
                Cumulative(intArrayOf(0, 1, 2), longArrayOf(2L, 2L, 2L), longArrayOf(1L, 1L, 1L), 1L),
                Linear(longArrayOf(1L, -1L), intArrayOf(3, 0), LinearOp.GE, 2L),
                Linear(longArrayOf(1L, -1L), intArrayOf(3, 1), LinearOp.GE, 2L),
                Linear(longArrayOf(1L, -1L), intArrayOf(3, 2), LinearOp.GE, 2L),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L))
        val solver = BacktrackSolver(problem.bake(), LpSolveContext.Production, relaxation = null)
        val result = assertIs<MinimizeResult.Optimal>(solver.minimize(objective))
        assertEquals(6.0, result.objective)
    }

    @Test
    fun `standalone satisfaction should leave real problems undecided without a relaxation`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val solver = BacktrackSolver(problem.bake(), LpSolveContext.Production, relaxation = null)
        assertIs<SolveResult.Unknown>(solver.solve())
    }

    @Test
    fun `standalone optimization should leave real problems undecided without a relaxation`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val solver = BacktrackSolver(problem.bake(), LpSolveContext.Production, relaxation = null)
        assertIs<MinimizeResult.Unknown>(solver.minimize(objective))
    }
}
