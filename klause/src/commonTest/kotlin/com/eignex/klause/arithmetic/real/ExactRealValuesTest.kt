package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExactRealValuesTest {
    @Test
    fun `exact comparison should complete beyond 100000 arithmetic steps`() {
        val sum = wideExponentialSum()
        val zero = BigFraction.ZERO.toExactRealValue()

        assertEquals(1, sum.compareExactly(zero))
    }

    @Test
    fun `approximation should complete beyond 100000 arithmetic steps`() {
        val sum = wideExponentialSum()

        val approx = sum.approximate()

        assertTrue(approx.isFinite() && approx > 460.0)
    }

    @Test
    fun `exact comparison should respect caller execution control on unrecognized equalities`() {
        val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(), AlgebraicArithmetic())
        val left = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(BigFraction.ONE))
        val half = arithmetic.function(
            ExactRealFunction.EXP,
            arithmetic.rational(BigFraction.ofLong(2).reciprocal()),
        )
        val right = arithmetic.multiply(listOf(half, half))
        val budget = ArithmeticBudget(ExecutionControl.Never, 2_000L)

        assertNull(left.compareExactly(right, budget))
        assertEquals(2_000L, budget.spent)
    }

    @Test
    fun `approximation should respect caller execution control and charge its work budget`() {
        val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(), AlgebraicArithmetic())
        val value = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(BigFraction.ONE))
        val tight = ArithmeticBudget(ExecutionControl.Never, 5L)

        assertTrue(value.approximate(tight).isNaN())
        assertEquals(5L, tight.spent)

        val funded = ArithmeticBudget(ExecutionControl.Never, 10_000L)
        val approx = value.approximate(funded)
        assertTrue(approx > 2.71 && approx < 2.72)
        assertTrue(funded.spent > 0L)
    }

    private fun wideExponentialSum(): ExactRealValue {
        val algebraic = AlgebraicArithmetic()
        val denominator = BigFraction.ofLong(1000L).reciprocal()
        val operands = (1..460).map { index ->
            ExactRealExpression.Function(
                ExactRealFunction.EXP,
                ExactRealExpression.Algebraic(algebraic.rational(BigFraction.ofLong(index.toLong()) * denominator)),
            )
        }
        return ExactRealValue(ExactRealExpression.Sum(operands))
    }
}
