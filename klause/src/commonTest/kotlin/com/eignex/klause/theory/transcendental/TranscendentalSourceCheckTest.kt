package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals

class TranscendentalSourceCheckTest {
    @Test
    fun `negating an invalid log should not create a witness`() {
        val logarithm = TranscendentalExpression.Function(TranscendentalFunction.LOG, constant(0))
        val equality = TranscendentalFormula.Atom(logarithm, PolynomialRelation.EQ, constant(1))
        val source = TranscendentalFormula.Not(equality)

        val result = checker().check(source)

        assertEquals(SourceTruth.DOMAIN_INVALID, result)
    }

    @Test
    fun `inactive numeric conditional branch should not impose a log domain`() {
        val logarithm = TranscendentalExpression.Function(TranscendentalFunction.LOG, constant(0))
        val choice = TranscendentalExpression.Conditional(
            TranscendentalFormula.BooleanVariable(SourceBoolId(0)),
            constant(1),
            logarithm,
        )
        val equality = TranscendentalFormula.Atom(choice, PolynomialRelation.EQ, constant(1))

        val result = checker(booleanArrayOf(true)).check(equality)

        assertEquals(SourceTruth.TRUE, result)
    }

    @Test
    fun `disjunction should require defined arithmetic in each atom`() {
        val logarithm = TranscendentalExpression.Function(TranscendentalFunction.LOG, constant(-1))
        val equality = TranscendentalFormula.Atom(logarithm, PolynomialRelation.EQ, constant(1))
        val source = TranscendentalFormula.Or(listOf(TranscendentalFormula.Constant(true), equality))

        val result = checker().check(source)

        assertEquals(SourceTruth.DOMAIN_INVALID, result)
    }

    @Test
    fun `inactive Boolean conditional branch should not impose a log domain`() {
        val logarithm = TranscendentalExpression.Function(TranscendentalFunction.LOG, constant(0))
        val equality = TranscendentalFormula.Atom(logarithm, PolynomialRelation.EQ, constant(1))
        val source = TranscendentalFormula.Conditional(
            TranscendentalFormula.BooleanVariable(SourceBoolId(0)),
            TranscendentalFormula.Constant(true),
            equality,
        )

        val result = checker(booleanArrayOf(true)).check(source)

        assertEquals(SourceTruth.TRUE, result)
    }

    @Test
    fun `strict function inequality should be certified by rational separation`() {
        val exponential = TranscendentalExpression.Function(TranscendentalFunction.EXP, constant(1))
        val source = TranscendentalFormula.Atom(exponential, PolynomialRelation.GT, constant(2))

        val result = checker().check(source)

        assertEquals(SourceTruth.TRUE, result)
    }

    @Test
    fun `undecided equality should not block a high precision disjunct`() {
        val sin2 = TranscendentalExpression.Function(TranscendentalFunction.SIN, constant(2))
        val sin1 = TranscendentalExpression.Function(TranscendentalFunction.SIN, constant(1))
        val cos1 = TranscendentalExpression.Function(TranscendentalFunction.COS, constant(1))
        val doubled = TranscendentalExpression.Product(listOf(constant(2), sin1, cos1))
        val equalAtom = TranscendentalFormula.Atom(sin2, PolynomialRelation.EQ, doubled)
        val exp1 = TranscendentalExpression.Function(TranscendentalFunction.EXP, constant(1))
        val approx = TranscendentalExpression.Constant(
            PolynomialExpression.Constant.of(
                parseBigInt("2718281828459045235360287471352662497757247093699959574966967"),
                parseBigInt("1" + "0".repeat(60)),
            ),
        )
        val closeAtom = TranscendentalFormula.Atom(exp1, PolynomialRelation.GT, approx)
        val source = TranscendentalFormula.Or(listOf(equalAtom, closeAtom))

        val result = checker().check(source)

        assertEquals(SourceTruth.TRUE, result)
    }

    private fun checker(bools: BooleanArray = booleanArrayOf()): TranscendentalSourceCheck = TranscendentalSourceCheck(
        ExactRealArithmetic(TranscendentalArithmetic(), AlgebraicArithmetic()),
        emptyList(),
        bools,
    )

    private fun constant(value: Long): TranscendentalExpression.Constant {
        val fraction = BigFraction.ofLong(value)
        return TranscendentalExpression.Constant(PolynomialExpression.Constant.of(fraction.num, fraction.den))
    }
}
