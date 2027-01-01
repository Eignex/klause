package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatedImplicationGraph
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ImpliedBoundSeparatorTest {

    @Test
    fun `cancelled probing should leave the separator free to retry`() {
        val problem = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))))
            .bake()
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, LinearObjective(boolWeights = LongArray(2))).build(session)
        val point = DoubleArray(relaxation.model.n)
        point[relaxation.boolColOf[0]] = 1.0
        val separator = ImpliedBoundSeparator(maxCandidates = 1, buildGraph = Problem::propagatedImplicationGraph)
        val budget = PresolveBudget(Long.MAX_VALUE)
        val stopDuringProbe = budget.orSpent(ExecutionControl { budget.rootConstructionEntries > 0L })

        val interrupted = separator.separate(CutContext(problem, relaxation, point, session, stopDuringProbe))
        val retried = separator.separate(CutContext(problem, relaxation, point, session))

        assertTrue(interrupted.isEmpty())
        val cut = retried.single()
        assertTrue(cut.global)
        assertTrue(!holds(cut, point))
    }

    private fun holds(cut: Cut, x: DoubleArray): Boolean {
        var lhs = 0.0
        for (k in cut.cols.indices) lhs += cut.coeffs[k] * x[cut.cols[k]]
        return when (cut.rel) {
            Relation.LE -> lhs <= cut.rhs + 1e-9
            Relation.GE -> lhs >= cut.rhs - 1e-9
            Relation.EQ -> abs(lhs - cut.rhs) <= 1e-9
        }
    }

    @Test
    fun `implied bound cut should hold exactly when the implication holds`() {
        val boolColOf = intArrayOf(0, 1)
        for (fromPos in booleanArrayOf(true, false)) {
            for (toPos in booleanArrayOf(true, false)) {
                val cut = ImpliedBoundSeparator.impliedBoundCut(
                    Lit.make(0, fromPos),
                    Lit.make(1, toPos),
                    boolColOf,
                ) ?: error("expected a cut for distinct mapped variables")
                assertEquals(Relation.LE, cut.rel)
                assertTrue(cut.global)
                for (xu in 0..1) {
                    for (xv in 0..1) {
                        val x = doubleArrayOf(xu.toDouble(), xv.toDouble())
                        val litFrom = if (fromPos) xu == 1 else xu == 0
                        val litTo = if (toPos) xv == 1 else xv == 0
                        val implicationHolds = !litFrom || litTo
                        assertEquals(
                            implicationHolds,
                            holds(cut, x),
                            "polarity from=$fromPos to=$toPos at (u=$xu, v=$xv)",
                        )
                    }
                }
            }
        }
    }

    @Test
    fun `implied bound cut should be null for the same variable or an unmapped column`() {
        val boolColOf = intArrayOf(0, -1)
        assertNull(ImpliedBoundSeparator.impliedBoundCut(Lit.make(0, true), Lit.make(0, false), boolColOf), "same var")
        assertNull(ImpliedBoundSeparator.impliedBoundCut(Lit.make(0, true), Lit.make(1, true), boolColOf), "unmapped")
    }
}
