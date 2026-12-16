package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class IndependentClauseGradientTest {
    @Test
    fun `independent folds should retain leaf visit order`() {
        val folds = listOf(
            BoolFoldDefinition(4, intArrayOf(Lit.make(3, true), Lit.make(0, true)), true),
            BoolFoldDefinition(2, intArrayOf(Lit.make(1, false), Lit.make(3, true)), false),
        )
        val canonical = LinearObjective(longArrayOf(3, 5, 7, 0, 9))
        val proof = assertIs<IndependentClauseProof.Ordered>(
            IndependentClauseProof.prove(5, folds, canonical, ExecutionControl.Never),
        )

        val objective = assertNotNull(proof.objective(canonical, 0, ExecutionControl.Never))

        assertContentEquals(intArrayOf(3, 0, 1), objective.boolLeafVars)
    }

    @Test
    fun `independent folds should retain the ordinary preparation debit`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val folds = listOf(
            BoolFoldDefinition(3, intArrayOf(Lit.make(1, false), Lit.make(0, true)), true),
            BoolFoldDefinition(2, intArrayOf(Lit.make(0, true)), false),
        )
        val canonical = LinearObjective(longArrayOf(3, 5, 0, 9))
        var generalWork = 0L
        val generalStop = ExecutionControl(accounting = WorkMeter { generalWork += it })
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, IntArray(0), folds, generalStop, clausesOnly = true))
        assertIs<FunctionalObjective>(sweep.functionalObjective(canonical, generalStop, compactBoolean = true))
        var orderedWork = 0L
        val orderedStop = ExecutionControl(accounting = WorkMeter { orderedWork += it })

        val proof = assertIs<IndependentClauseProof.Ordered>(
            IndependentClauseProof.prove(problem.numBoolVars, folds, canonical, orderedStop),
        )
        assertNotNull(proof.objective(canonical, problem.numFactors, orderedStop))

        assertEquals(generalWork, orderedWork)
    }

    @Test
    fun `dependent or competing folds should use general ordering`() {
        val first = BoolFoldDefinition(1, intArrayOf(Lit.make(0, true)), true)
        val variants = listOf(
            BoolFoldDefinition(2, intArrayOf(Lit.make(1, true)), true),
            BoolFoldDefinition(1, intArrayOf(Lit.make(2, true)), false),
        )
        val canonical = LinearObjective(longArrayOf(0, 4, 7))

        for (next in variants) {
            val proof = IndependentClauseProof.prove(3, listOf(first, next), canonical, ExecutionControl.Never)

            assertEquals(IndependentClauseProof.Declined, proof)
        }
    }

    @Test
    fun `independent fold deltas should include signed term weights`() {
        val folds = listOf(BoolFoldDefinition(1, intArrayOf(Lit.make(0, true)), true))
        val canonical = LinearObjective(longArrayOf(2, -7))
        val proof = assertIs<IndependentClauseProof.Ordered>(
            IndependentClauseProof.prove(2, folds, canonical, ExecutionControl.Never),
        )
        val objective = assertNotNull(proof.objective(canonical, 0, ExecutionControl.Never))

        val delta = objective.deltaIfApplied(Assignment(2, 0), Move.BoolFlip(0))

        assertEquals(-5.0, delta)
    }
}
