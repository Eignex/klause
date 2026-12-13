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

internal fun nlIsZero(value: PolynomialExpression): PolynomialRealFormula =
    rational(value)?.let { PolynomialRealFormula.Constant(it.isZero) } ?: relation(value, PolynomialRelation.EQ, ZERO)

internal fun nlIsNegative(value: PolynomialExpression): PolynomialRealFormula =
    rational(value)?.let { PolynomialRealFormula.Constant(it.signum() < 0) }
        ?: relation(value, PolynomialRelation.LT, ZERO)

internal fun NlExpressionValue.Number.signBit(): PolynomialRealFormula? {
    val sign = rational(expression)?.signum()
    if (sign != null && sign != 0) return PolynomialRealFormula.Constant(sign < 0)
    return negativeZero?.let { or(listOf(nlIsNegative(expression), it)) }
}

internal fun NlExpressionValue.Number.negatedZero(): PolynomialRealFormula? =
    nlAllSigns(listOf(nlIsZero(expression), negativeZero?.let(::not)))

internal fun nlAllSigns(signs: List<PolynomialRealFormula?>): PolynomialRealFormula? {
    if (FALSE in signs) return FALSE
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
): PolynomialRealFormula? {
    if (zero == FALSE) return FALSE
    val first = left.signBit() ?: return null
    val second = right.signBit() ?: return null
    return and(listOf(zero, not(equivalent(first, second))))
}
