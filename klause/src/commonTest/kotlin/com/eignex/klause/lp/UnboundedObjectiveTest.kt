package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linear.ExactWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class UnboundedObjectiveTest {
    private fun zeroWitness(): ExactWitness = object : ExactWitness {
        override fun at(column: Int): BigFraction = BigFraction.ZERO
        override fun truth(variable: Int): Boolean = false
    }

    @Test
    fun `unbounded direction should succeed above 128 factors rows and objective terms`() {
        val count = 140
        val factors = List(count) { i ->
            Linear(intArrayOf(1), intArrayOf(i), LinearOp.LE, 0)
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 0) },
            factors = factors,
            openIntLo = BooleanArray(count) { true },
            openIntHi = BooleanArray(count) { true },
        )
        val terms = IntArray(count) { it }
        val coefficients = LongArray(count) { 1L }

        val unbounded = problem.objectiveUnboundedBelow(
            terms = terms,
            coefficients = coefficients,
            witness = zeroWitness(),
            cancellation = ExecutionControl.Never,
            onWork = {},
        )

        assertIs<DescendingDirection.Found>(unbounded)
    }

    @Test
    fun `unbounded direction should admit scalars wider than 4096 bits`() {
        val wide = BIG_ONE shl 4200
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 0) },
            factors = listOf(
                Linear(intArrayOf(0, 1), arrayOf(wide, -wide), LinearOp.LE, wide),
            ),
            openIntLo = BooleanArray(2) { true },
            openIntHi = BooleanArray(2) { true },
        )

        val unbounded = problem.objectiveUnboundedBelow(
            terms = intArrayOf(0),
            coefficients = longArrayOf(1L),
            witness = zeroWitness(),
            cancellation = ExecutionControl.Never,
            onWork = {},
        )

        assertIs<DescendingDirection.Found>(unbounded)
    }

    @Test
    fun `unbounded direction should reject a bounded cone above 128 factors`() {
        val count = 140
        val factors = List(count) { i ->
            Linear(intArrayOf(1), intArrayOf(i), LinearOp.GE, 0)
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 0) },
            factors = factors,
            openIntLo = BooleanArray(count) { true },
            openIntHi = BooleanArray(count) { true },
        )

        val unbounded = problem.objectiveUnboundedBelow(
            terms = IntArray(count) { it },
            coefficients = LongArray(count) { 1L },
            witness = zeroWitness(),
            cancellation = ExecutionControl.Never,
            onWork = {},
        )

        assertEquals(DescendingDirection.None, unbounded)
    }

    @Test
    fun `unbounded direction should return null when stopped by cancellation`() {
        val count = 140
        val factors = List(count) { i ->
            Linear(intArrayOf(1), intArrayOf(i), LinearOp.LE, 0)
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 0) },
            factors = factors,
            openIntLo = BooleanArray(count) { true },
            openIntHi = BooleanArray(count) { true },
        )
        var polls = 0

        val unbounded = problem.objectiveUnboundedBelow(
            terms = IntArray(count) { it },
            coefficients = LongArray(count) { 1L },
            witness = zeroWitness(),
            cancellation = ExecutionControl { ++polls > 4 },
            onWork = {},
        )

        assertNull(unbounded)
    }
}
