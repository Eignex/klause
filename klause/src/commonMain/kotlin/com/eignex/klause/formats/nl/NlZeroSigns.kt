package com.eignex.klause.formats.nl

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.equivalent
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.rational
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.util.numbers.BigFraction

private val FALSE = PolynomialRealFormula.Constant(false)
private val ZERO = constant(BigFraction.ZERO)

internal fun nlIsZero(
    value: PolynomialExpression,
    constantSign: (PolynomialExpression) -> Int? = { rational(it)?.signum() },
): PolynomialRealFormula =
    constantSign(value)?.let { PolynomialRealFormula.Constant(it == 0) }
        ?: relation(value, PolynomialRelation.EQ, ZERO)

internal fun nlIsNegative(
    value: PolynomialExpression,
    constantSign: (PolynomialExpression) -> Int? = { rational(it)?.signum() },
): PolynomialRealFormula =
    constantSign(value)?.let { PolynomialRealFormula.Constant(it < 0) }
        ?: relation(value, PolynomialRelation.LT, ZERO)

internal fun NlExpressionValue.Number.signBit(
    constantSign: (PolynomialExpression) -> Int? = { rational(it)?.signum() },
): PolynomialRealFormula? {
    val sign = constantSign(expression)
    if (sign != null && sign != 0) return PolynomialRealFormula.Constant(sign < 0)
    return negativeZero?.let { or(listOf(nlIsNegative(expression, constantSign), it)) }
}

internal fun NlExpressionValue.Number.negatedZero(
    constantSign: (PolynomialExpression) -> Int? = { rational(it)?.signum() },
): PolynomialRealFormula? =
    nlAllSigns(listOf(nlIsZero(expression, constantSign), negativeZero?.let(::not)))

internal fun nlAllSigns(signs: List<PolynomialRealFormula?>): PolynomialRealFormula? {
    if (signs.isEmpty() || FALSE in signs) return FALSE
    if (null in signs) return null
    return and(signs.filterNotNull())
}

internal fun nlSelectZeroSign(
    condition: PolynomialRealFormula,
    whenTrue: PolynomialRealFormula?,
    whenFalse: PolynomialRealFormula?,
): PolynomialRealFormula? {
    if (condition is PolynomialRealFormula.Constant) return if (condition.value) whenTrue else whenFalse
    if (whenTrue == whenFalse) return whenTrue
    if (whenTrue == null || whenFalse == null) return null
    return or(listOf(and(listOf(condition, whenTrue)), and(listOf(not(condition), whenFalse))))
}

internal fun nlSignedZero(
    zero: PolynomialRealFormula,
    left: NlExpressionValue.Number,
    right: NlExpressionValue.Number,
    constantSign: (PolynomialExpression) -> Int? = { rational(it)?.signum() },
): PolynomialRealFormula? {
    if (zero == FALSE) return FALSE
    val first = left.signBit(constantSign) ?: return null
    val second = right.signBit(constantSign) ?: return null
    return and(listOf(zero, not(equivalent(first, second))))
}
