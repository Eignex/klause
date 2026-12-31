package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.NonlinearOperator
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
    fun `enclosed sqrt should report undefined on negative arguments`() {
        val result = exactArith.applyUnary(NonlinearOperator.Sqrt, exactArith.constant(BigFraction.ofLong(-1L)))

        assertEquals(EnclosedEvalResult.Undefined, result)
    }

    @Test
    fun `enclosed sqrt should report indeterminate on intervals straddling zero`() {
        val result = approxArith.applyUnary(NonlinearOperator.Sqrt, EnclosedValue(RealBox(-0.5, 0.5), exact = null))

        assertEquals(EnclosedEvalResult.Indeterminate, result)
    }

    @Test
    fun `enclosed log should report undefined at zero`() {
        assertEquals(EnclosedEvalResult.Undefined, exactArith.applyUnary(NonlinearOperator.Log, EnclosedValue.ZERO))
    }

    @Test
    fun `enclosed atanh should report undefined at one`() {
        val one = exactArith.constant(BigFraction.ONE)

        assertEquals(EnclosedEvalResult.Undefined, exactArith.applyUnary(NonlinearOperator.Atanh, one))
    }

    @Test
    fun `enclosed division should compute exact quotients for nonzero divisors`() {
        val one = exactArith.constant(BigFraction.ONE)
        val two = exactArith.constant(BigFraction.ofLong(2L))

        val result = exactArith.divide(one, two)

        assertEquals(BigFraction.of(1L, 2L), assertIs<EnclosedEvalResult.Value>(result).value.exact)
    }

    @Test
    fun `enclosed division should report undefined on zero divisor`() {
        val result = exactArith.divide(exactArith.constant(BigFraction.ONE), EnclosedValue.ZERO)

        assertEquals(EnclosedEvalResult.Undefined, result)
    }

    @Test
    fun `enclosed division should report indeterminate on zero-containing divisor box`() {
        val wideZero = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        val result = approxArith.divide(exactArith.constant(BigFraction.ONE), wideZero)

        assertEquals(EnclosedEvalResult.Indeterminate, result)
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
    fun `enclosed power should report undefined for non-integer powers of negative bases`() {
        val result = exactArith.evalPower(
            exactArith.constant(BigFraction.ofLong(-2L)),
            exactArith.constant(BigFraction.of(1L, 2L)),
        )

        assertEquals(EnclosedEvalResult.Undefined, result)
    }

    @Test
    fun `enclosed power should report indeterminate when an exponent box crosses an integer on a negative base`() {
        val result = approxArith.evalPower(
            exactArith.constant(BigFraction.ofLong(-2L)),
            EnclosedValue(RealBox(1.5, 2.5), exact = null),
        )

        assertEquals(EnclosedEvalResult.Indeterminate, result)
    }

    @Test
    fun `enclosed power should report undefined for negative powers of zero`() {
        val result = exactArith.evalPower(EnclosedValue.ZERO, exactArith.constant(BigFraction.MINUS_ONE))

        assertEquals(EnclosedEvalResult.Undefined, result)
    }

    @Test
    fun `enclosed piecewise should evaluate to zero at zero`() {
        val slopes = listOf(BigFraction.ONE, BigFraction.ofLong(3L))
        val breaks = listOf(BigFraction.ofLong(2L))

        val result = exactArith.evalPiecewise(slopes, breaks, EnclosedValue.ZERO)

        assertEquals(BigFraction.ZERO, assertIs<EnclosedEvalResult.Value>(result).value.exact)
    }

    @Test
    fun `enclosed piecewise should apply slope changes past breakpoints`() {
        val slopes = listOf(BigFraction.ONE, BigFraction.ofLong(3L))
        val breaks = listOf(BigFraction.ofLong(2L))

        val result = exactArith.evalPiecewise(slopes, breaks, exactArith.constant(BigFraction.ofLong(4L)))

        assertEquals(BigFraction.ofLong(8L), assertIs<EnclosedEvalResult.Value>(result).value.exact)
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
    fun `enclosed inequality should accept disjoint values`() {
        val positive = exactArith.constant(BigFraction.ofLong(2L))
        val negative = exactArith.constant(BigFraction.ofLong(-2L))

        assertEquals(KleeneTruth.TRUE, compareEnclosedNe(positive, negative))
    }

    @Test
    fun `enclosed equality should report indeterminate when an interval contains the target`() {
        val ambiguous = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        assertEquals(KleeneTruth.INDETERMINATE, compareEnclosedEq(ambiguous, EnclosedValue.ZERO))
    }

    @Test
    fun `kleene complementarity should accept an active lower bound within relative slack`() {
        val tol = RationalTolerance.of(1e-6, 1e-3)
        val activity = exactArith.constant(BigFraction.ofLong(2L))

        val truth = checkKleeneComplementarity(
            BigFraction.of(10005L, 10L), BigFraction.ofLong(1000L), null, activity, tol, 1e-6,
        )

        assertEquals(KleeneTruth.TRUE, truth)
    }

    @Test
    fun `kleene complementarity should reject an interior coordinate with nonzero activity`() {
        val tol = RationalTolerance.of(1e-6, 1e-3)
        val activity = exactArith.constant(BigFraction.ofLong(-2L))

        val truth = checkKleeneComplementarity(
            BigFraction.ofLong(5L), BigFraction.ZERO, BigFraction.ofLong(10L), activity, tol, 1e-6,
        )

        assertEquals(KleeneTruth.FALSE, truth)
    }

    @Test
    fun `kleene complementarity should report indeterminate when activity straddles zero at an interior point`() {
        val tol = RationalTolerance.of(1e-6, 1e-3)
        val activity = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        val truth = checkKleeneComplementarity(
            BigFraction.ofLong(5L), BigFraction.ZERO, BigFraction.ofLong(10L), activity, tol, 1e-6,
        )

        assertEquals(KleeneTruth.INDETERMINATE, truth)
    }

    @Test
    fun `enclosed all-different should accept disjoint exact and inexact values`() {
        val values = mutableListOf(
            exactArith.constant(BigFraction.ONE),
            exactArith.constant(BigFraction.ofLong(2L)),
            EnclosedValue(RealBox(4.0, 5.0), exact = null),
        )

        assertEquals(KleeneTruth.TRUE, checkEnclosedAllDifferent(values) {})
    }

    @Test
    fun `enclosed all-different should reject duplicate exact values`() {
        val one = exactArith.constant(BigFraction.ONE)
        val values = mutableListOf(one, one, EnclosedValue(RealBox(4.0, 5.0), exact = null))

        assertEquals(KleeneTruth.FALSE, checkEnclosedAllDifferent(values) {})
    }

    @Test
    fun `enclosed all-different should report indeterminate on overlapping enclosures`() {
        val values = mutableListOf(
            exactArith.constant(BigFraction.ONE),
            exactArith.constant(BigFraction.ofLong(2L)),
            EnclosedValue(RealBox(1.5, 2.5), exact = null),
        )

        assertEquals(KleeneTruth.INDETERMINATE, checkEnclosedAllDifferent(values) {})
    }
}
