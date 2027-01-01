package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.integerPowerOrNull
import com.eignex.klause.lowering.powerBounds
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntExpr

internal fun Lowering.liftPower(base: IntExpr, exponent: Int): IntExpr {
    val operand = materializeIntVar(lift(base))
    val domain = intDomains[operand]
    if (isOpen(operand) && exponent > 0) {
        if (exponent == 1) return IntColumn(operand)
        val even = exponent % 2 == 0
        val lo = when {
            even -> 0L
            isOpenLower(operand) -> null
            else -> integerPowerOrNull(domain.min, exponent)
        }
        val hi = if (even || isOpenUpper(operand)) null else integerPowerOrNull(domain.max, exponent)
        val result = newInt(lo ?: Long.MIN_VALUE, hi ?: Long.MAX_VALUE)
        markOpen(result, lo == null, hi == null)
        factors += Power(operand, exponent, result)
        return IntColumn(result)
    }
    val bounds = requireNotNull(powerBounds(domain.min, domain.max, exponent)) { "Power domain overflows Long" }
    val result = newInt(bounds.first, bounds.last)
    factors += Power(operand, exponent, result)
    return IntColumn(result)
}
