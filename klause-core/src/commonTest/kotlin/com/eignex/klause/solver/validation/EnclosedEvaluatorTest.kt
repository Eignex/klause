package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class EnclosedEvaluatorTest {
    private val exactArith = EnclosedArithmetic(exactLiterals = true, checkpoint = {})
    private val approxArith = EnclosedArithmetic(exactLiterals = false, checkpoint = {})

    @Test
    fun `enclosed sqrt should evaluate positive arguments`() {
        val result = exactArith.applyUnary(NonlinearOperator.Sqrt, exactArith.constant(BigFraction.ofLong(4L)))

        assertEquals(2.0, assertIs<EnclosedEvalResult.Value>(result).value.box.midpoint(), 1e-12)
    }

    @Test
    fun `enclosed unary operators should classify out-of-domain and straddling inputs`() {
        val straddling = EnclosedValue(RealBox(-0.5, 0.5), exact = null)
        val cases = listOf(
            Triple(NonlinearOperator.Sqrt, exactArith.constant(BigFraction.ofLong(-1L)), EnclosedEvalResult.Undefined),
            Triple(NonlinearOperator.Sqrt, straddling, EnclosedEvalResult.Indeterminate),
            Triple(NonlinearOperator.Log, EnclosedValue.ZERO, EnclosedEvalResult.Undefined),
            Triple(NonlinearOperator.Atanh, exactArith.constant(BigFraction.ONE), EnclosedEvalResult.Undefined),
        )
        for ((op, input, expected) in cases) {
            val arith = if (input.exact == null) approxArith else exactArith
            assertEquals(expected, arith.applyUnary(op, input))
        }
    }

    @Test
    fun `enclosed division should compute exact quotients for nonzero divisors`() {
        val result = exactArith.divide(
            exactArith.constant(BigFraction.ONE),
            exactArith.constant(BigFraction.ofLong(2L)),
        )

        assertEquals(BigFraction.of(1L, 2L), assertIs<EnclosedEvalResult.Value>(result).value.exact)
    }

    @Test
    fun `enclosed division should classify zero and zero-containing divisors`() {
        val one = exactArith.constant(BigFraction.ONE)
        val cases = listOf(
            Triple(exactArith, EnclosedValue.ZERO, EnclosedEvalResult.Undefined),
            Triple(approxArith, EnclosedValue(RealBox(-1.0, 1.0), exact = null), EnclosedEvalResult.Indeterminate),
        )
        for ((arith, divisor, expected) in cases) {
            assertEquals(expected, arith.divide(one, divisor))
        }
    }

    @Test
    fun `enclosed power should compute exact odd powers of negative bases`() {
        val result = exactArith.evalPower(
            exactArith.constant(BigFraction.ofLong(-2L)),
            exactArith.constant(BigFraction.ofLong(3L)),
        )

        assertEquals(BigFraction.ofLong(-8L), assertIs<EnclosedEvalResult.Value>(result).value.exact)
    }

    @Test
    fun `enclosed power should classify undefined and indeterminate base-exponent combinations`() {
        val negTwo = exactArith.constant(BigFraction.ofLong(-2L))
        val cases = listOf(
            Triple(negTwo, exactArith.constant(BigFraction.of(1L, 2L)), EnclosedEvalResult.Undefined),
            Triple(negTwo, EnclosedValue(RealBox(1.5, 2.5), exact = null), EnclosedEvalResult.Indeterminate),
            Triple(EnclosedValue.ZERO, exactArith.constant(BigFraction.MINUS_ONE), EnclosedEvalResult.Undefined),
        )
        for ((base, exp, expected) in cases) {
            val arith = if (exp.exact == null) approxArith else exactArith
            assertEquals(expected, arith.evalPower(base, exp))
        }
    }

    @Test
    fun `enclosed piecewise should evaluate at zero and past breakpoints`() {
        val slopes = listOf(BigFraction.ONE, BigFraction.ofLong(3L))
        val breaks = listOf(BigFraction.ofLong(2L))
        val cases = listOf(
            EnclosedValue.ZERO to BigFraction.ZERO,
            exactArith.constant(BigFraction.ofLong(4L)) to BigFraction.ofLong(8L),
        )
        for ((x, expected) in cases) {
            val actual = assertIs<EnclosedEvalResult.Value>(exactArith.evalPiecewise(slopes, breaks, x)).value.exact
            assertEquals(expected, actual)
        }
    }

    @Test
    fun `enclosed negation should flip negative zero`() {
        val negZero = exactArith.constant(BigFraction.ZERO, negativeZero = true)

        val result = assertIs<EnclosedEvalResult.Value>(exactArith.negate(negZero))

        assertEquals(false, result.value.negativeZero)
    }

    @Test
    fun `enclosed atan2 should preserve the branch sign of negative zero`() {
        val negZero = exactArith.constant(BigFraction.ZERO, negativeZero = true)
        val minusOne = exactArith.constant(BigFraction.MINUS_ONE)

        val result = assertIs<EnclosedEvalResult.Value>(approxArith.atan2(negZero, minusOne))

        assertEquals(true, result.value.box.upper < 0.0)
    }

    @Test
    fun `enclosed equality should report indeterminate when an interval contains the target`() {
        val ambiguous = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        assertEquals(KleeneTruth.INDETERMINATE, compareEnclosedEq(ambiguous, EnclosedValue.ZERO))
    }

    @Test
    fun `kleene complementarity should classify active lower interior nonzero and straddling activities`() {
        val tol = RationalTolerance.of(1e-6, 1e-3)
        val interiorBounds = BigFraction.ZERO to BigFraction.ofLong(10L)
        val five = BigFraction.ofLong(5L)
        val cases = listOf(
            Triple(
                BigFraction.of(10005L, 10L),
                BigFraction.ofLong(1000L) to null,
                exactArith.constant(BigFraction.ofLong(2L)),
            ) to KleeneTruth.TRUE,
            Triple(five, interiorBounds, exactArith.constant(BigFraction.ofLong(-2L))) to KleeneTruth.FALSE,
            Triple(five, interiorBounds, EnclosedValue(RealBox(-1.0, 1.0), exact = null)) to KleeneTruth.INDETERMINATE,
        )
        for ((input, expected) in cases) {
            val (point, bounds, activity) = input
            assertEquals(expected, checkKleeneComplementarity(point, bounds.first, bounds.second, activity, tol, 1e-6))
        }
    }

    @Test
    fun `enclosed all-different should classify disjoint duplicate and overlapping enclosures`() {
        val one = exactArith.constant(BigFraction.ONE)
        val two = exactArith.constant(BigFraction.ofLong(2L))
        val cases = listOf(
            mutableListOf(one, two, EnclosedValue(RealBox(4.0, 5.0), exact = null)) to KleeneTruth.TRUE,
            mutableListOf(one, one, EnclosedValue(RealBox(4.0, 5.0), exact = null)) to KleeneTruth.FALSE,
            mutableListOf(one, two, EnclosedValue(RealBox(1.5, 2.5), exact = null)) to KleeneTruth.INDETERMINATE,
        )
        for ((values, expected) in cases) {
            assertEquals(expected, checkEnclosedAllDifferent(values) {})
        }
    }
}
