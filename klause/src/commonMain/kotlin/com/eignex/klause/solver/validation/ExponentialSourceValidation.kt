package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.outwardInterval
import com.eignex.util.numbers.BigFraction

internal fun SourceExponentialFunction.valueBounds(
    values: List<BigFraction>,
    stop: ExecutionControl,
): RationalInterval? {
    val argument = values[input].outwardInterval() ?: return null
    stop.charge(1L)
    if (stop()) return null
    val left = numericalExponential(argument.lo) { stop.charge(1L) }
    val right = if (argument.isSingleton) left else numericalExponential(argument.hi) { stop.charge(1L) }
    if (stop()) return null
    return RationalInterval(requireNotNull(BigFraction.ofDouble(left.lower)),
        BigFraction.ofDouble(right.upper) ?: return null)
}
