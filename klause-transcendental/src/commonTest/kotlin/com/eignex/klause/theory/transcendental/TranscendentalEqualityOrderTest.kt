package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class TranscendentalEqualityOrderTest {
    private val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(ExecutionControl.Never),
        AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl.Never)))

    @Test
    fun `rows that read each other should all hold at the solved point`() {
        val formula = and(isZero(1L to 2, -2L to 1, constant = -1), isZero(3L to 3, -1L to 2), isExpOfX(1))

        val point = assertNotNull(solve(formula, listOf(1, 0, 0, 0)))

        assertEquals(SourceTruth.TRUE, truthOf(formula, point))
    }

    @Test
    fun `a value on a bound should be kept when another coordinate can move`() {
        val bound = TranscendentalFormula.Atom(functionVariable(2), PolynomialRelation.LE, functionConstant(2))
        val formula = and(bound, isExpOfX(1), isZero(1L to 1, -1L to 2))

        val point = assertNotNull(solve(formula, listOf(1, 2, 2)))

        assertEquals(BigFraction.ofLong(2), point[2].rational)
        assertEquals(SourceTruth.TRUE, truthOf(formula, point))
    }

    @Test
    fun `an integer should keep its value`() {
        val formula = and(isExpOfX(1), isZero(1L to 1, -1L to 2))

        val point = assertNotNull(solve(formula, listOf(0, 0, 3), integers = setOf(2)))

        assertEquals(BigFraction.ofLong(3), point[2].rational)
        assertEquals(SourceTruth.TRUE, truthOf(formula, point))
    }

    @Test
    fun `a pinned coordinate should keep its value`() {
        val formula = and(isExpOfX(1), isZero(1L to 1, -1L to 2))
        val three = mapOf(2 to BigFraction.ofLong(3))
        val pins = PolynomialCondition(lower = three, upper = three)

        val point = assertNotNull(solve(formula, listOf(0, 0, 3), pins = pins))

        assertEquals(BigFraction.ofLong(3), point[2].rational)
        assertEquals(SourceTruth.TRUE, truthOf(formula, point))
    }

    @Test
    fun `a row under a condition that holds should be solved`() {
        val condition = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val guarded = TranscendentalFormula.Or(listOf(
            TranscendentalFormula.Not(condition), isZero(1L to 1, -1L to 2)))
        val formula = and(isExpOfX(1), guarded)

        val point = assertNotNull(solve(formula, listOf(1, 0, 0), bools = booleanArrayOf(true)))

        assertEquals(SourceTruth.TRUE, truthOf(formula, point, booleanArrayOf(true)))
    }

    @Test
    fun `equalities that share every coordinate should have no solved point`() {
        val formula = and(isExpOfX(1), isZero(1L to 1, 1L to 0, constant = -3))

        assertNull(solve(formula, listOf(1, 2)))
    }

    private fun solve(
        formula: TranscendentalFormula,
        proposal: List<Long>,
        bools: BooleanArray = BooleanArray(0),
        integers: Set<Int> = emptySet(),
        pins: PolynomialCondition = PolynomialCondition(),
    ): List<ExactRealValue>? = TranscendentalEqualityOrder(formula, arithmetic).solve(
        proposal.map { arithmetic.rational(BigFraction.ofLong(it)) }, bools, integers, pins,
    )

    private fun truthOf(
        formula: TranscendentalFormula,
        point: List<ExactRealValue>,
        bools: BooleanArray = BooleanArray(0),
    ): SourceTruth = TranscendentalSourceCheck(arithmetic, point, bools).check(formula)

    private fun and(vararg operands: TranscendentalFormula) = TranscendentalFormula.And(operands.toList())

    private fun functionVariable(id: Int) = TranscendentalExpression.Variable(SourceRealId(id))

    private fun functionConstant(value: Long) =
        TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BigFraction.ofLong(value)))

    private fun expOf(id: Int) = TranscendentalExpression.Function(ExactRealFunction.EXP, functionVariable(id))

    // exp(x) equals the coordinate [result].
    private fun isExpOfX(result: Int) =
        TranscendentalFormula.Atom(expOf(0), PolynomialRelation.EQ, functionVariable(result))

    private fun isZero(vararg terms: Pair<Long, Int>, constant: Long = 0): TranscendentalFormula {
        val products = terms.map { (factor, id) ->
            TranscendentalExpression.Product(listOf(functionConstant(factor), functionVariable(id)))
        }
        val sum = TranscendentalExpression.Sum(products + functionConstant(constant))
        return TranscendentalFormula.Atom(sum, PolynomialRelation.EQ, functionConstant(0))
    }
}
