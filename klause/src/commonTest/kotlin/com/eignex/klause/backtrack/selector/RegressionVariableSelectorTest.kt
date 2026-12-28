package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class RegressionVariableSelectorTest {

    @Test
    fun `a reused selector should be copied per solve`() {
        val selector = RegressionVariableSelector.linUcb(seed = 1L)
        BacktrackSolver(permutation(2).bake()).solve(BacktrackParams(variableSelector = selector, randomSeed = 0L))

        val n = 8
        val r = BacktrackSolver(permutation(n).bake())
            .solve(BacktrackParams(variableSelector = selector, randomSeed = 0L))
        val sat = assertIs<SolveResult.Sat>(r)
        assertEquals((0L until n.toLong()).toSet(), sat.assignment.ints.toSet())
    }

    @Test
    fun `a reused selector should be copied per minimize`() {
        val selector = RegressionVariableSelector.linUcb(seed = 1L)
        BacktrackSolver(permutation(2).bake()).solve(BacktrackParams(variableSelector = selector, randomSeed = 0L))

        val n = 5
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L, 4L, 5L))
        val params = BacktrackParams(variableSelector = selector, randomSeed = 0L)
        val r = BacktrackSolver(permutation(n).bake()).minimize(objective, params)
        assertIs<MinimizeResult.Optimal>(r)
    }

    @Test
    fun `pick should select an open variable when domain valueCount reaches int max value`() {
        val problem = intColumns(IntDomain(0L, Int.MAX_VALUE.toLong() - 1L))
        val session = PropagationSession(problem)
        val picked = RegressionVariableSelector.linUcb(seed = 1L).pick(session, Random(0))
        assertEquals(VarRef.IntVar(0), picked)
    }

    @Test
    fun `pick should select an open variable when domain valueCount saturates at long max value`() {
        val problem = intColumns(
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(0L, 5_000_000_000L),
            IntDomain(0L, 1L),
        )
        val session = PropagationSession(problem)
        val picked = RegressionVariableSelector.linUcb(seed = 1L).pick(session, Random(0))
        assertTrue(picked in setOf(VarRef.IntVar(0), VarRef.IntVar(1), VarRef.IntVar(2)))
    }

    @Test
    fun `solve should branch and satisfy constraints on wide integer domains`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
                IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            ),
            AllDifferent(intArrayOf(0, 1)),
        )
        val r = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                variableSelector = RegressionVariableSelector.linUcb(seed = 1L),
                randomSeed = 0L,
            ),
        )
        val sat = assertIs<SolveResult.Sat>(r)
        assertNotEquals(sat.assignment.ints[0], sat.assignment.ints[1])
    }

    @Test
    fun `pick should remain non-null after repeated activity rescales`() {
        val problem = intColumns(IntDomain(0L, 4L))
        val session = PropagationSession(problem)
        val selector = RegressionVariableSelector.linUcb(seed = 1L)
            .withTuning(BacktrackTuning(regressionActivityDecay = 1e-100))
        assertEquals(VarRef.IntVar(0), selector.pick(session, Random(0)))
        repeat(6) {
            selector.onConflict(VarRef.IntVar(0), PropagationResult.Unsat())
        }
        assertEquals(VarRef.IntVar(0), selector.pick(session, Random(0)))
    }

    private fun permutation(n: Int) = intProblem(
        Array(n) { IntDomain(0, (n - 1).toLong()) },
        AllDifferent(IntArray(n) { it }),
    )
}
