package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.powerBySquaring

@InternalKlauseApi
class PolynomialRealLowering(
    firstAuxiliaryReal: Int,
    private val captureConditional: ((PolynomialConditional) -> Unit)? = null,
) {
    var realCount = firstAuxiliaryReal
        private set
    private val definitions = ArrayList<PolynomialRealFormula>()

    fun formula(assertions: List<PolynomialRealFormula>): PolynomialRealFormula = and(assertions + definitions)

    fun opaqueReal(): PolynomialExpression.Variable {
        if (realCount == Int.MAX_VALUE) throw PolynomialSourceInterrupted()
        return PolynomialExpression.Variable(SourceRealId(realCount++))
    }

    fun conditional(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialExpression,
        whenFalse: PolynomialExpression,
    ): PolynomialExpression {
        if (condition is PolynomialRealFormula.Constant) return if (condition.value) whenTrue else whenFalse
        val value = opaqueReal()
        definitions.add(PolynomialSelection(value.id, condition, whenTrue, whenFalse))
        captureConditional?.invoke(PolynomialConditional(value.id.index, condition, whenTrue, whenFalse))
        return value
    }

    @InternalKlauseApi
    companion object {
        fun constant(value: BigFraction): PolynomialExpression.Constant =
            PolynomialExpression.Constant.of(value)

        fun rational(value: PolynomialExpression): BigFraction? =
            (value as? PolynomialExpression.Constant)?.fraction()

        fun sum(
            operands: List<PolynomialExpression>,
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): PolynomialExpression {
            if (operands.all { it is PolynomialExpression.Constant }) {
                return constant(
                    operands.fold(BigFraction.ZERO) { value, operand ->
                        foldCoefficient(value, rational(operand)!!, cancellation, multiply = false)
                    },
                )
            }
            return if (operands.size == 1) operands.single() else PolynomialExpression.Sum(operands)
        }

        fun product(
            operands: List<PolynomialExpression>,
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): PolynomialExpression {
            if (operands.all { it is PolynomialExpression.Constant }) {
                return constant(
                    operands.fold(BigFraction.ONE) { value, operand ->
                        foldCoefficient(value, rational(operand)!!, cancellation, multiply = true)
                    },
                )
            }
            return if (operands.size == 1) operands.single() else PolynomialExpression.Product(operands)
        }

        fun negate(
            operand: PolynomialExpression,
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): PolynomialExpression =
            product(listOf(constant(BigFraction.MINUS_ONE), operand), cancellation)

        fun power(
            base: PolynomialExpression,
            exponent: Int,
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): PolynomialExpression {
            require(exponent >= 0) { "negative polynomial exponent" }
            return when (exponent) {
                0 -> constant(BigFraction.ONE)
                1 -> base
                else -> {
                    val coefficient = rational(base) ?: return PolynomialExpression.Power(base, exponent)
                    val minimumBits = coefficient.maxBitLength() - 1L
                    if (minimumBits * exponent + 1 > Int.MAX_VALUE) return PolynomialExpression.Power(base, exponent)
                    constant(powerBySquaring(coefficient, BigFraction.ONE, exponent, {}) { a, b ->
                        foldCoefficient(a, b, cancellation, multiply = true)
                    })
                }
            }
        }

        private fun foldCoefficient(
            left: BigFraction,
            right: BigFraction,
            cancellation: ExecutionControl,
            multiply: Boolean,
        ): BigFraction {
            cancellation.polynomialSourceCheckpoint()
            val value = if (multiply) left * right else left + right
            cancellation.polynomialSourceCheckpoint(1)
            return value
        }

        fun relation(
            left: PolynomialExpression,
            op: PolynomialRelation,
            right: PolynomialExpression,
        ): PolynomialRealFormula = PolynomialRealFormula.Atom(left, op, right)

        fun not(operand: PolynomialRealFormula): PolynomialRealFormula = when (operand) {
            is PolynomialRealFormula.Constant -> PolynomialRealFormula.Constant(!operand.value)
            is PolynomialRealFormula.Not -> operand.operand
            else -> PolynomialRealFormula.Not(operand)
        }

        fun and(operands: List<PolynomialRealFormula>): PolynomialRealFormula =
            connective(operands, absorbing = false) { PolynomialRealFormula.And(it) }

        fun or(operands: List<PolynomialRealFormula>): PolynomialRealFormula =
            connective(operands, absorbing = true) { PolynomialRealFormula.Or(it) }

        private inline fun connective(
            operands: List<PolynomialRealFormula>,
            absorbing: Boolean,
            join: (List<PolynomialRealFormula>) -> PolynomialRealFormula,
        ): PolynomialRealFormula {
            val absorber = PolynomialRealFormula.Constant(absorbing)
            if (absorber in operands) return absorber
            val neutral = PolynomialRealFormula.Constant(!absorbing)
            val values = operands.filter { it != neutral }
            return when (values.size) {
                0 -> neutral
                1 -> values.single()
                else -> join(values)
            }
        }

        fun equivalent(left: PolynomialRealFormula, right: PolynomialRealFormula): PolynomialRealFormula =
            and(listOf(or(listOf(not(left), right)), or(listOf(left, not(right)))))

        fun conditional(
            condition: PolynomialRealFormula,
            whenTrue: PolynomialRealFormula,
            whenFalse: PolynomialRealFormula,
        ): PolynomialRealFormula = or(listOf(and(listOf(condition, whenTrue)), and(listOf(not(condition), whenFalse))))
    }
}

@InternalKlauseApi
class PolynomialConditional(
    val coordinate: Int,
    val condition: PolynomialRealFormula,
    val whenTrue: PolynomialExpression,
    val whenFalse: PolynomialExpression,
)

@InternalKlauseApi
class PolynomialSourceInterrupted : RuntimeException("polynomial source lowering interrupted")

@InternalKlauseApi
open class PolynomialSourceRepresentationDeclined(message: String) : RuntimeException(message)

@InternalKlauseApi
class RecordedClauseLimitExceeded(message: String) : PolynomialSourceRepresentationDeclined(message)

@InternalKlauseApi
fun ExecutionControl.polynomialSourceCheckpoint(units: Long = 0) {
    if (pollStop()) throw PolynomialSourceInterrupted()
    if (units > 0) charge(units)
    if (admission?.exhausted == true || (units > 0 && pollStop())) throw PolynomialSourceInterrupted()
}

@InternalKlauseApi
fun constantRationalPower(
    base: BigFraction,
    exponent: Int,
    cancellation: ExecutionControl,
): BigFraction {
    if (exponent == 0 || base == BigFraction.ONE) return BigFraction.ONE
    if (base.isZero) return BigFraction.ZERO
    if (base == BigFraction.MINUS_ONE) return if ((exponent and 1) == 0) BigFraction.ONE else BigFraction.MINUS_ONE
    if (exponent == 1) return base
    val minimumBits = base.maxBitLength() - 1L
    if (minimumBits > (Int.MAX_VALUE - 1L) / exponent) {
        throw PolynomialSourceRepresentationDeclined("constant power exceeds representable bit width")
    }
    val resultBits = minimumBits * exponent + 1L
    if (resultBits > 4096L) cancellation.polynomialSourceCheckpoint(resultBits / Long.SIZE_BITS)
    return powerBySquaring(base, BigFraction.ONE, exponent, { cancellation.polynomialSourceCheckpoint(1L) }) { a, b ->
        a * b
    }
}

@InternalKlauseApi
fun algebraicFixing(
    variable: PolynomialExpression,
    value: AlgebraicReal,
    checkpoint: () -> Unit = {},
): PolynomialRealFormula {
    checkpoint()
    fun constant(number: BigFraction): PolynomialExpression = PolynomialExpression.Constant.of(number)
    fun atom(relation: PolynomialRelation, number: BigFraction): PolynomialRealFormula =
        PolynomialRealFormula.Atom(variable, relation, constant(number))
    value.rational?.let { return atom(PolynomialRelation.EQ, it) }
    val polynomial = PolynomialExpression.Sum(buildList {
        value.definingPolynomial.forEachCoefficient { index, coefficient ->
            checkpoint()
            if (!coefficient.isZero) {
                add(PolynomialExpression.Product(listOf(constant(coefficient),
                    PolynomialExpression.Power(variable, index))))
            }
        }
    })
    return PolynomialRealFormula.And(listOf(
        PolynomialRealFormula.Atom(polynomial, PolynomialRelation.EQ, constant(BigFraction.ZERO)),
        atom(PolynomialRelation.GT, value.lowerBound), atom(PolynomialRelation.LT, value.upperBound),
    ))
}
