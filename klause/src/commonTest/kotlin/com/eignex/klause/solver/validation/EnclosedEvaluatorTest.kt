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
    fun `enclosed unary domain checks should separate valid undefined and indeterminate arguments`() {
        val positive = exactArith.constant(BigFraction.ofLong(4L))
        val negative = exactArith.constant(BigFraction.ofLong(-1L))
        val straddling = EnclosedValue(RealBox(-0.5, 0.5), exact = null)

        val sqrtOk = assertIs<EnclosedEvalResult.Value>(exactArith.applyUnary(NonlinearOperator.Sqrt, positive))
        assertEquals(2.0, sqrtOk.value.box.midpoint(), 1e-12)
        assertEquals(EnclosedEvalResult.Undefined, exactArith.applyUnary(NonlinearOperator.Sqrt, negative))
        assertEquals(EnclosedEvalResult.Indeterminate, approxArith.applyUnary(NonlinearOperator.Sqrt, straddling))
        assertEquals(EnclosedEvalResult.Undefined, exactArith.applyUnary(NonlinearOperator.Log, EnclosedValue.ZERO))
        assertEquals(
            EnclosedEvalResult.Undefined,
            exactArith.applyUnary(NonlinearOperator.Atanh, exactArith.constant(BigFraction.ONE)),
        )
    }

    @Test
    fun `enclosed division should report undefined on zero and indeterminate on zero-containing box`() {
        val one = exactArith.constant(BigFraction.ONE)
        val two = exactArith.constant(BigFraction.ofLong(2L))
        val half = assertIs<EnclosedEvalResult.Value>(exactArith.divide(one, two))
        val wideZero = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        assertEquals(BigFraction.of(1L, 2L), half.value.exact)
        assertEquals(EnclosedEvalResult.Undefined, exactArith.divide(one, EnclosedValue.ZERO))
        assertEquals(EnclosedEvalResult.Indeterminate, approxArith.divide(one, wideZero))
    }

    @Test
    fun `enclosed power should enforce negative-base and integer-exponent semantics`() {
        val minusTwo = exactArith.constant(BigFraction.ofLong(-2L))
        val three = exactArith.constant(BigFraction.ofLong(3L))
        val half = exactArith.constant(BigFraction.of(1L, 2L))
        val wideExp = EnclosedValue(RealBox(1.5, 2.5), exact = null)

        val cubed = assertIs<EnclosedEvalResult.Value>(exactArith.evalPower(minusTwo, three))
        assertEquals(BigFraction.ofLong(-8L), cubed.value.exact)
        assertEquals(EnclosedEvalResult.Undefined, exactArith.evalPower(minusTwo, half))
        assertEquals(EnclosedEvalResult.Indeterminate, approxArith.evalPower(minusTwo, wideExp))
        assertEquals(
            EnclosedEvalResult.Undefined,
            exactArith.evalPower(EnclosedValue.ZERO, exactArith.constant(BigFraction.MINUS_ONE)),
        )
    }

    @Test
    fun `enclosed piecewise evaluation should anchor hinges at zero`() {
        val slopes = listOf(BigFraction.ONE, BigFraction.ofLong(3L))
        val breaks = listOf(BigFraction.ofLong(2L))

        val atZero = assertIs<EnclosedEvalResult.Value>(
            exactArith.evalPiecewise(slopes, breaks, EnclosedValue.ZERO),
        )
        val atFour = assertIs<EnclosedEvalResult.Value>(
            exactArith.evalPiecewise(slopes, breaks, exactArith.constant(BigFraction.ofLong(4L))),
        )

        assertEquals(BigFraction.ZERO, atZero.value.exact)
        assertEquals(BigFraction.ofLong(8L), atFour.value.exact)
    }

    @Test
    fun `enclosed signed zero should propagate through negation and atan2`() {
        val negZero = exactArith.constant(BigFraction.ZERO, negativeZero = true)
        val posZero = assertIs<EnclosedEvalResult.Value>(exactArith.negate(negZero))
        val minusOne = exactArith.constant(BigFraction.MINUS_ONE)

        assertEquals(false, posZero.value.negativeZero)
        val negAngle = assertIs<EnclosedEvalResult.Value>(approxArith.atan2(negZero, minusOne))
        val posAngle = assertIs<EnclosedEvalResult.Value>(approxArith.atan2(posZero.value, minusOne))
        assertEquals(true, negAngle.value.box.upper < 0.0)
        assertEquals(true, posAngle.value.box.lower > 0.0)
    }

    @Test
    fun `enclosed comparisons and kleene complementarity should classify true false and indeterminate`() {
        val tol = RationalTolerance.of(1e-6, 1e-3)
        val positiveActivity = exactArith.constant(BigFraction.ofLong(2L))
        val negativeActivity = exactArith.constant(BigFraction.ofLong(-2L))
        val ambiguousActivity = EnclosedValue(RealBox(-1.0, 1.0), exact = null)

        assertEquals(
            KleeneTruth.TRUE,
            checkKleeneComplementarity(
                BigFraction.of(10005L, 10L), BigFraction.ofLong(1000L), null, positiveActivity, tol, 1e-6,
            ),
        )
        assertEquals(
            KleeneTruth.FALSE,
            checkKleeneComplementarity(
                BigFraction.ofLong(5L), BigFraction.ZERO, BigFraction.ofLong(10L), negativeActivity, tol, 1e-6,
            ),
        )
        assertEquals(
            KleeneTruth.INDETERMINATE,
            checkKleeneComplementarity(
                BigFraction.ofLong(5L), BigFraction.ZERO, BigFraction.ofLong(10L), ambiguousActivity, tol, 1e-6,
            ),
        )
        assertEquals(KleeneTruth.TRUE, compareEnclosedNe(positiveActivity, negativeActivity))
        assertEquals(KleeneTruth.INDETERMINATE, compareEnclosedEq(ambiguousActivity, EnclosedValue.ZERO))
    }

    @Test
    fun `enclosed all-different should distinguish disjoint duplicates and overlapping boxes`() {
        val a = exactArith.constant(BigFraction.ONE)
        val b = exactArith.constant(BigFraction.ofLong(2L))
        val inexactMid = EnclosedValue(RealBox(1.5, 2.5), exact = null)
        val inexactHigh = EnclosedValue(RealBox(4.0, 5.0), exact = null)

        assertEquals(KleeneTruth.TRUE, checkEnclosedAllDifferent(mutableListOf(a, b, inexactHigh)) {})
        assertEquals(KleeneTruth.FALSE, checkEnclosedAllDifferent(mutableListOf(a, a, inexactHigh)) {})
        assertEquals(KleeneTruth.INDETERMINATE, checkEnclosedAllDifferent(mutableListOf(a, b, inexactMid)) {})
    }
}
