package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.FloatLpStatus
import com.eignex.klause.lp.engine.solveLp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals

class CumulativeTimeIndexedTest {

    private val eps = 1e-6

    private fun sumStartBound(problem: Problem, taskStarts: IntArray, timeIndexed: Boolean): Double {
        val obj = LinearObjective(
            intCoefficients = LongArray(problem.numIntVars) { if (it in taskStarts) 1L else 0L },
        )
        val relaxation = CpToLpRelaxation(problem, obj, cumulativeTimeIndexed = timeIndexed)
            .build(PropagationSession(problem))
        val sol = solveLp(relaxation.model)
        assertEquals(FloatLpStatus.OPTIMAL, sol.status)
        return sol.objectiveValue
    }

    @Test
    fun `time indexed relaxation should be exact for single-machine total completion time`() {
        // Serial starts 0, 3, 6 sum to 9; the plain LP admits all at zero.
        val p = intProblem(
            Array(3) { IntDomain(0, 20) },
            Cumulative(intArrayOf(0, 1, 2), longArrayOf(3, 3, 3), longArrayOf(1, 1, 1), 1),
        )
        assertEquals(0.0, sumStartBound(p, intArrayOf(0, 1, 2), timeIndexed = false), eps)
        assertEquals(9.0, sumStartBound(p, intArrayOf(0, 1, 2), timeIndexed = true), eps)
    }

    @Test
    fun `time indexed relaxation should reformulate a disjunctive factor`() {
        val p = intProblem(Array(3) { IntDomain(0, 20) }, Cumulative.unary(intArrayOf(0, 1, 2), longArrayOf(2, 3, 4)))
        assertEquals(0.0, sumStartBound(p, intArrayOf(0, 1, 2), timeIndexed = false), eps)
        assertEquals(7.0, sumStartBound(p, intArrayOf(0, 1, 2), timeIndexed = true), eps)
    }

    @Test
    fun `time indexed relaxation should decline start boxes whose span or end overflows Long`() {
        val p = intProblem(
            arrayOf(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE - 1L)),
            Cumulative(intArrayOf(0), longArrayOf(3L), longArrayOf(1L), 1L),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(0L))
        val session = PropagationSession(p)

        val bare = CpToLpRelaxation(p, obj, cumulativeTimeIndexed = false).build(session)
        val timed = CpToLpRelaxation(p, obj, cumulativeTimeIndexed = true).build(session)

        assertEquals(bare.model.n, timed.model.n)
        assertEquals(bare.model.m, timed.model.m)
    }
}
