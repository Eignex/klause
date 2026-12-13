package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.util.numbers.BigFraction

internal fun SourceExponentialFunction.valueBounds(
    values: List<BigFraction>,
    stop: ExecutionControl,
): RationalInterval? {
    val declaredBase = base
    if (declaredBase == BigFraction.ONE) return RationalInterval(BigFraction.ONE, BigFraction.ONE)
    val value = values[input]
    val argument = if (declaredBase == null) value.outwardInterval() else {
        val scale = logarithmValueBounds(declaredBase, stop) ?: return null
        val lower = (if (value.signum() >= 0) scale.lower else scale.upper) * value
        val upper = (if (value.signum() >= 0) scale.upper else scale.lower) * value
        val lo = lower.outwardInterval()?.lo ?: return null
        val hi = upper.outwardInterval()?.hi ?: return null
        FloatInterval(lo, hi)
    } ?: return null
    return exponentialValueBounds(argument, stop)
}

internal fun SourceLogisticFunction.valueBounds(values: List<BigFraction>, stop: ExecutionControl): RationalInterval? {
    val value = values[input]
    val nonnegative = value.signum() >= 0
    val exponent = (if (nonnegative) value.negated() else value).outwardInterval() ?: return null
    val decay = exponentialValueBounds(exponent, stop) ?: return null
    val lowerQuotient = (BigFraction.ONE + decay.upper).reciprocal()
    val upperQuotient = (BigFraction.ONE + decay.lower).reciprocal()
    return if (nonnegative) RationalInterval(lowerQuotient, upperQuotient)
    else RationalInterval(BigFraction.ONE - upperQuotient, BigFraction.ONE - lowerQuotient)
}

private fun exponentialValueBounds(argument: FloatInterval, stop: ExecutionControl): RationalInterval? {
    stop.charge(1L)
    if (stop()) return null
    val left = numericalExponential(argument.lo) { stop.charge(1L) }
    val right = if (argument.isSingleton) left else numericalExponential(argument.hi) { stop.charge(1L) }
    if (stop()) return null
    return RationalInterval(requireNotNull(BigFraction.ofDouble(left.lower)),
        BigFraction.ofDouble(right.upper) ?: return null)
}
