package com.eignex.klause.solver.neighborhood

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.realProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class JointRepairNeighborhoodTest {
    private fun neighborhood(integers: Int, vararg rows: Factor): JointRepairNeighborhood {
        val model = realProblem(
            *rows,
            intBounds = IntBounds.fromModelBounds(LongArray(integers), LongArray(integers) { 1L }, null, null),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        return assertNotNull(JointRepairNeighborhood.prepare(model, ExecutionControl.Never))
    }

    private fun joinedToReal(integer: Int): Factor =
        Linear(intArrayOf(integer), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0)

    @Test
    fun `repair should free related integers through a real bridge and retain unrelated pins`() {
        val repair = neighborhood(3, joinedToReal(1), joinedToReal(2))
        repair.guide(mapOf(SourceCoordinate(SourceCoordinate.Kind.Integer, 2) to 0.5))

        val condition = repair.propose(List(4) { BigFraction.ZERO }, booleanArrayOf(), 2, 1,
            BigFraction.ONE, BigFraction.ONE)

        assertEquals(mapOf(0 to BigFraction.ZERO), condition.lower)
        assertEquals(condition.lower, condition.upper)
        assertEquals(BigFraction.ONE, condition.cutoff)
    }

    @Test
    fun `initial rounding should pin all integer centers and leave continuous coordinates free`() {
        val repair = neighborhood(1)

        val condition = repair.propose(listOf(BigFraction.ONE, BigFraction.ZERO), booleanArrayOf(true),
            1, 0, BigFraction.ONE, null)

        assertEquals(mapOf(0 to BigFraction.ONE), condition.lower)
        assertEquals(condition.lower, condition.upper)
        assertEquals(mapOf(0 to true), condition.bools)
    }
}
