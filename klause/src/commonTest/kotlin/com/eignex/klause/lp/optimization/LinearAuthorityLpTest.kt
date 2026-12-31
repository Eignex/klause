package com.eignex.klause.lp.optimization

import com.eignex.klause.ir.linear.exactColumnLower
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearAuthorityLpTest {
    @Test
    fun `exact solve should admit wide scalars and more than 128 variables when funded`() {
        val wide = BigFraction.of((BIG_ONE shl 4200) + BIG_ONE, BIG_ONE shl 4200)
        val variables = 135
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0), listOf(BigFraction.MINUS_ONE), wide.negated()),
        ) + List(variables - 1) { index ->
            exactColumnLower(index + 1, BigFraction.ZERO)
        }
        val costs = List(variables) { if (it == 0) BigFraction.ONE else BigFraction.ZERO }

        val solved = LinearAuthorityLp(SourceLpBudget()).use { lp ->
            lp.solve(rows, costs, BigFraction.ZERO, ExecutionControl.Never)
        }

        val outcome = assertNotNull(solved)
        assertEquals(wide, outcome.result.lowerBound)
        assertEquals(wide, assertNotNull(outcome.result.exactPrimal)[0])
        assertEquals(BigFraction.ONE, assertNotNull(outcome.boundWeights)[0])
    }

    @Test
    fun `exact solve should stop when caller funding is exhausted`() {
        val funding = SourceLpFunding(1024L, Long.MAX_VALUE).also { it.grant(1024L) }
        val rows = listOf(exactColumnLower(0, BigFraction.ONE))

        val solved = LinearAuthorityLp(SourceLpBudget(funding = funding)).use { lp ->
            lp.solve(rows, listOf(BigFraction.ONE), BigFraction.ZERO, ExecutionControl.Never)
        }

        assertNull(solved)
        assertTrue(funding.exhausted)
    }

    @Test
    fun `advice outside a present side should use its exact endpoint`() {
        val lower = ExactLpSide(ExactLpNumber.of(0L))
        val upper = ExactLpSide(ExactLpNumber.of(1L))
        for (strict in listOf(false, true)) {
            val bounds = ExactLpBounds(lower.copy(strict = strict), upper.copy(strict = strict))

            assertEquals(BigFraction.ZERO, bounds.projectGuidance(-Double.MIN_VALUE))
            assertEquals(BigFraction.ONE, bounds.projectGuidance(1.0000000000000002))
        }
    }

    @Test
    fun `rounded endpoint advice should retain the exact rational endpoint`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val twoThirds = third + third
        val bounds = ExactLpBounds(ExactLpSide(ExactLpNumber.of(third)), ExactLpSide(ExactLpNumber.of(twoThirds)))

        assertEquals(third, bounds.projectGuidance(third.toDouble()))
        assertEquals(twoThirds, bounds.projectGuidance(twoThirds.toDouble()))
    }

    @Test
    fun `an absent side should leave advice open in that direction`() {
        val side = ExactLpSide(ExactLpNumber.of(0L))
        for ((bounds, value) in listOf(
            ExactLpBounds(lower = side) to 2.0,
            ExactLpBounds(upper = side) to -2.0,
            ExactLpBounds() to 2.0,
            ExactLpBounds() to -2.0,
        )) {
            assertEquals(BigFraction.ofLong(value.toLong()), bounds.projectGuidance(value))
        }
    }

    @Test
    fun `nonfinite advice should remain unavailable for every bound shape`() {
        val side = ExactLpSide(ExactLpNumber.of(0L))
        for (bounds in listOf(ExactLpBounds(), ExactLpBounds(lower = side),
            ExactLpBounds(upper = side), ExactLpBounds(side, side))) {
            for (value in listOf(Double.NaN, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)) {
                assertNull(bounds.projectGuidance(value))
            }
        }
    }

    @Test
    fun `finite advice for a fixed coordinate should use its exact value`() {
        val side = ExactLpSide(ExactLpNumber.of(1L))
        val bounds = ExactLpBounds(side, side)

        for (value in listOf(-2.0, 0.0, 1.0, 2.0)) {
            assertEquals(BigFraction.ONE, bounds.projectGuidance(value))
        }
    }
}
