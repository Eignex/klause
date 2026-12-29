package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BinaryColumnSubstitutionGrowthTest {
    @Test
    fun `growth must fund copying the existing Boolean columns`() {
        val row = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1)
        val problem = Problem(1024, 2, Array(2) { IntDomain(0, 1) }, listOf(row))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(128L)

        val result = BinaryColumnSubstitution.substituteOnMatrix(matrix, control = budget.slice(128L))

        assertTrue(result.interrupted)
        assertEquals(problem.numBoolVars, matrix.numBoolVars)
        assertTrue(matrix.isLive(0))
        assertTrue(BinaryColumnSubstitution.substituteOnMatrix(matrix).changed)
    }

    @Test
    fun `aborted objective and row growth reuses the same ordered columns on retry`() {
        val channel = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1)
        val row = Linear(IntArray(5) { 1 }, IntArray(5) { it }, LinearOp.GE, 1)
        val problem = Problem(1, 5, Array(5) { IntDomain(0, 1) }, listOf(channel, row))
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 3, 5, 0, 7))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, objective, foldSingleVar = false))
        val stop = ExecutionControl { matrix.numBoolVars == 5 }

        assertTrue(BinaryColumnSubstitution.substituteOnMatrix(matrix, control = stop).interrupted)
        assertEquals(1, matrix.numBoolVars)
        assertEquals(1, matrix.occurrences.numBoolVars)
        assertEquals(1, matrix.occurrences.boolDegree(0))
        assertFalse(matrix.modified)

        assertTrue(BinaryColumnSubstitution.substituteOnMatrix(matrix).changed)
        val ints = LongArray(5)
        matrix.composedRebuilds().rebuildInto(booleanArrayOf(true, false, true, true, false), ints)
        assertContentEquals(longArrayOf(1, 0, 1, 0, 1), ints)
        assertContentEquals(longArrayOf(5, 3, 7, 0, 0), assertNotNull(matrix.objective).boolWeights)
    }
}
