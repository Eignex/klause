package com.eignex.klause.factor.arithmetic

import com.eignex.klause.arithmetic.polynomial.DENSE_COEFFICIENT_SLOTS
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.StructuralKeyBuilder
import com.eignex.klause.ir.VarRemap

/** Equality between a native real column and an owned exact scalar or closed analytic expression. */
class ExactRealEquality(
    /** Original real column. */
    val id: SourceRealId,
    /** Authoritative value; numerical approximations cannot constrain this equality. */
    val value: ExactRealValue,
) : Factor {
    override val variables = RealVars(intArrayOf(id.index))

    override fun remap(mapping: VarRemap): Factor = ExactRealEquality(SourceRealId(mapping.real(id.index)), value)

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.EXACT_REAL_EQUALITY) {
        int(id.index)
        expression(value.expression)
    }
}

private fun StructuralKeyBuilder.expression(root: ExactRealExpression) {
    fun text(value: String) = ints(value.map { it.code }.toIntArray())
    fun rootPolynomial(polynomial: RationalPolynomial, rootIndex: Int) {
        int(0)
        bool(false)
        int(rootIndex)
        if (polynomial.degree < DENSE_COEFFICIENT_SLOTS) {
            int(polynomial.degree + 1)
            for (degree in 0..polynomial.degree) text(polynomial[degree].toString())
        } else {
            int(-1)
            polynomial.forEachCoefficient { exponent, coefficient ->
                if (!coefficient.isZero) {
                    int(exponent)
                    text(coefficient.toString())
                }
            }
            int(-1)
        }
    }
    val pending = ArrayDeque<ExactRealExpression>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        when (val node = pending.removeLast()) {
            is ExactRealExpression.Algebraic -> {
                val rational = node.value.rational
                if (rational != null) {
                    int(0)
                    bool(true)
                    text(rational.toString())
                } else {
                    rootPolynomial(node.value.definingPolynomial, node.value.rootIndex)
                }
            }

            is ExactRealExpression.Root -> rootPolynomial(node.definingPolynomial, node.rootIndex)

            ExactRealExpression.Pi -> int(1)

            is ExactRealExpression.Function -> {
                int(2)
                enum(node.function)
                pending.addLast(node.argument)
            }

            is ExactRealExpression.Sum -> {
                int(3)
                val operands = node.operands
                int(operands.size)
                for (index in operands.lastIndex downTo 0) pending.addLast(operands[index])
            }

            is ExactRealExpression.Product -> {
                int(4)
                val operands = node.operands
                int(operands.size)
                for (index in operands.lastIndex downTo 0) pending.addLast(operands[index])
            }

            is ExactRealExpression.Power -> {
                int(5)
                int(node.exponent)
                pending.addLast(node.base)
            }
        }
    }
}
