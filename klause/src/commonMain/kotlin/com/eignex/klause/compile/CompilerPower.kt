package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.powerBounds
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntRef

internal fun Lowering.liftPower(base: IntExpr, exponent: Int): IntExpr {
    val operand = intVarOf(materializeIntVar(lift(base)).name)
    val domain = intDomains[operand]
    val bounds = requireNotNull(powerBounds(domain.min, domain.max, exponent)) { "Power domain overflows Long" }
    val name = newAuxIntVar(IntDomain(checkedInt(bounds.first) { "Power domain min" }.toLong(),
        checkedInt(bounds.last) { "Power domain max" }.toLong()))
    factors += Power(operand, exponent, intVarOf(name))
    return IntRef(name)
}
