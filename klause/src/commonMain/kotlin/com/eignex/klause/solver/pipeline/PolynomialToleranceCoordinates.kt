package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.ContinuousProduct
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.RealAbs
import com.eignex.klause.factor.arithmetic.RealArrayMinMax
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealProduct
import com.eignex.klause.factor.table.RealElement
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.equivalent
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.power
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.util.numbers.BigFraction

internal class PolynomialToleranceCoordinates(
    private val slack: PolynomialToleranceFormula,
    private val encoding: PolynomialEncodingContext,
) {
    // Read operands and results in their source roles even when the same coordinate plays both roles.
    fun relation(factor: Factor): PolynomialRealFormula? = when (factor) {
        is RealAbs -> slack.residual(real(factor.result), slack.absoluteValue(real(factor.operand)))
        is RealArrayMinMax -> extremum(factor)
        is RealElement -> element(factor)
        is RealProduct -> slack.residual(real(factor.result), product(listOf(integer(factor.intOperand),
            real(factor.realOperand))))
        is ContinuousProduct -> continuousProduct(factor)
        is Power -> power(factor)
        is RealFiniteDomain -> or(List(factor.size) {
            checkpoint()
            slack.member(real(factor.variable), fraction(factor.valueAt(it)))
        })
        else -> null
    }

    private fun extremum(factor: RealArrayMinMax): PolynomialRealFormula {
        val operands = factor.xs.map {
            checkpoint()
            real(it)
        }
        val value = if (operands.size == 1) operands.single() else encoding.privateReal().also { selected ->
            val bound = if (factor.max) PolynomialRelation.GE else PolynomialRelation.LE
            val bounds = operands.map { PolynomialRealFormula.Atom(selected, bound, it) }
            val cover = or(operands.map { equal(selected, it) })
            encoding.polynomial(and(bounds + cover))
        }
        return slack.residual(real(factor.result), value)
    }

    private fun element(factor: RealElement): PolynomialRealFormula {
        val index = integer(factor.idx)
        val result = real(factor.result)
        return or(List(factor.size) { offset ->
            checkpoint()
            val position = constant(BigFraction.ofLong(factor.indexOffset.toLong() + offset))
            val row = if (factor.arrIsVars) slack.residual(result, real(factor.entries[offset]))
            else slack.constantRow(result, fraction(factor.constants[offset]))
            and(listOf(equal(index, position), row))
        })
    }

    private fun continuousProduct(factor: ContinuousProduct): PolynomialRealFormula {
        val result = real(factor.result)
        val choices = factor.finiteChoices ?: return slack.residual(result,
            product(listOf(real(factor.a), real(factor.b))))
        val operand = real(choices.operand)
        val other = real(if (choices.operand == factor.a) factor.b else factor.a)
        // Guards identify the chosen member by exact value even when the source operand belongs to several bands.
        val selected = encoding.privateReal()
        val membership = or(List(choices.size) { index ->
            checkpoint()
            val member = fraction(choices.valueAt(index))
            val chosen = equal(selected, constant(member))
            if (choices.hasGuards) {
                val literal = choices.literalAt(index)
                val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(literal)))
                encoding.polynomial(equivalent(if (Lit.isPositive(literal)) variable else not(variable), chosen))
            }
            and(listOf(chosen, slack.member(operand, member)))
        })
        return and(listOf(membership, slack.residual(result, product(listOf(selected, other)))))
    }

    private fun power(factor: Power): PolynomialRealFormula {
        val result = encoding.real((factor.result as Power.Coordinate.Real).id)
        if (factor.exponent == 0) return slack.constantRow(result, BigFraction.ONE)
        val base = encoding.real((factor.base as Power.Coordinate.Real).id)
        return slack.residual(result, power(base, factor.exponent, encoding.cancellation))
    }

    private fun equal(left: PolynomialExpression, right: PolynomialExpression) =
        PolynomialRealFormula.Atom(left, PolynomialRelation.EQ, right)

    private fun real(id: Int): PolynomialExpression = encoding.real(SourceRealId(id))

    private fun integer(id: Int): PolynomialExpression = encoding.integer(SourceIntId(id))

    private fun fraction(value: Double): BigFraction = requireNotNull(BigFraction.ofDouble(value))

    private fun checkpoint(): Unit = encoding.cancellation.polynomialSourceCheckpoint(1)
}
