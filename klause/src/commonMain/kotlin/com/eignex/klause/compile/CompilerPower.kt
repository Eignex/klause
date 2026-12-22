package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.powerBounds
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntExpr

internal fun Lowering.liftPower(base: IntExpr, exponent: Int): IntExpr {
    val operand = materializeIntVar(lift(base))
    val domain = intDomains[operand]
    val bounds = requireNotNull(powerBounds(domain.min, domain.max, exponent)) { "Power domain overflows Long" }
    val result = newIntVar(IntDomain(checkedInt(bounds.first) { "Power domain min" }.toLong(),
        checkedInt(bounds.last) { "Power domain max" }.toLong()))
    factors += Power(operand, exponent, result)
    return IntColumn(result)
}
