package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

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

    @Test
    fun `direct evaluation should agree on repeated literals and unpriced folds`() {
        val problem = Problem(6, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val negative = Lit.make(0, false)
        val folds = listOf(
            BoolFoldDefinition(3, intArrayOf(Lit.make(0, true), negative), true),
            BoolFoldDefinition(4, intArrayOf(negative, negative), false),
            BoolFoldDefinition(5, intArrayOf(Lit.make(1, true), Lit.make(1, true)), true),
        )
        val canonical = LinearObjective(longArrayOf(2, 1, 0, 7, Long.MAX_VALUE, 0), constant = 9)
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, IntArray(0), folds, ExecutionControl.Never))
        val general = assertIs<FunctionalObjective>(sweep.functionalObjective(canonical, ExecutionControl.Never))
        val proof = assertIs<IndependentClauseProof.Ordered>(
            IndependentClauseProof.prove(problem.numBoolVars, folds, canonical, ExecutionControl.Never),
        )
        val direct = assertNotNull(proof.objective(canonical, problem.numFactors, ExecutionControl.Never))
        val assignment = Assignment(6, 0).also { it.setBool(1, true) }

        val move = Move.BoolFlip(0)
        val result = direct.evaluateExact(assignment) to direct.deltaIfApplied(assignment, move)

        assertEquals(general.evaluateExact(assignment) to general.deltaIfApplied(assignment, move), result)
    }

    @Test
    fun `independent gradient preparation should stop at the work limit`() {
        val folds = listOf(BoolFoldDefinition(1, intArrayOf(Lit.make(0, true)), true))
        val canonical = LinearObjective(longArrayOf(2, 3))
        val limit = 15L
        var accounted = 0L
        val stop = ExecutionControl(Cancellation { accounted >= limit }, WorkMeter { accounted += it })
        val proof = assertIs<IndependentClauseProof.Ordered>(IndependentClauseProof.prove(2, folds, canonical, stop))

        val result = proof.objective(canonical, 1, stop)

        assertNull(result)
        assertEquals(limit, accounted)
    }
}
