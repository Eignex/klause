package com.eignex.klause.lp.cut

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AssignmentObjectiveCutTest {

    @Test
    fun `cut should reach an inverse side`() {
        val p = intProblem(Array(6) { IntDomain(0, 4) }, Inverse(f = intArrayOf(0, 1, 2), g = intArrayOf(3, 4, 5)))
        val coef = longArrayOf(3L, 1L, 2L, 0L, 0L, 0L)
        val relaxation = CpToLpRelaxation(p, LinearObjective(intCoefficients = coef)).build(PropagationSession(p))
        val solution = requireNotNull(RevisedSimplex(relaxation.model).solve())

        val cut = AssignmentObjectiveCut(coef)
            .separate(CutContext(p, relaxation, solution.primal, PropagationSession(p)))
            .first { it.rel == Relation.GE }

        assertEquals(4L, cut.rhs)
        assertEquals(3, cut.cols.size)
    }

    @Test
    fun `assignment cut should stop when the separator work allowance is exhausted`() {
        val n = 32
        val coef = LongArray(n) { (it + 1).toLong() }
        val p = intProblem(Array(n) { IntDomain(1L, n.toLong()) }, AllDifferent(IntArray(n) { it }))
        val session = PropagationSession(p)
        val relaxation = CpToLpRelaxation(p, LinearObjective(intCoefficients = coef)).build(session)
        val primal = DoubleArray(relaxation.model.n) { 1.0 }

        val full = AssignmentObjectiveCut(coef).separate(CutContext(p, relaxation, primal, session))
        val capped = AssignmentObjectiveCut(coef).separate(
            CutContext(p, relaxation, primal, session, workLimit = 4_000L),
        )

        assertEquals(1, full.size)
        assertTrue(capped.isEmpty())
    }

    @Test
    fun `assignment cut should stop when cancellation triggers during flow search`() {
        val n = 32
        val coef = LongArray(n) { (it + 1).toLong() }
        val p = intProblem(Array(n) { IntDomain(1L, n.toLong()) }, AllDifferent(IntArray(n) { it }))
        val session = PropagationSession(p)
        val relaxation = CpToLpRelaxation(p, LinearObjective(intCoefficients = coef)).build(session)
        val primal = DoubleArray(relaxation.model.n) { 1.0 }
        var polls = 0
        val cancel = ExecutionControl { ++polls >= 12 }

        val cancelled = AssignmentObjectiveCut(coef).separate(
            CutContext(p, relaxation, primal, session, cancellation = cancel),
        )

        assertTrue(cancelled.isEmpty())
    }
}
