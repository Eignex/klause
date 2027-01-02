package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BigFraction

internal fun QuadraticObjectiveSpec.evaluateExact(
    arithmetic: AlgebraicArithmetic,
    coordinate: (QuadraticVariable) -> AlgebraicReal,
): AlgebraicReal {
    var value = arithmetic.rational(constant.fraction())
    for (term in terms) {
        arithmetic.arithmetic.step()
        var product = coordinate(term.first)
        term.second?.let { product = arithmetic.multiply(product, coordinate(it)) }
        val coefficient = term.coefficient.fraction()
        value = arithmetic.add(value, arithmetic.multiply(arithmetic.rational(coefficient), product))
    }
    arithmetic.arithmetic.step()
    return value
}

internal fun OptimalityTolerance?.closesDeclaredGap(
    incumbent: AlgebraicReal, bound: AlgebraicReal, sense: ObjectiveSense, arithmetic: AlgebraicArithmetic,
): Boolean {
    if (this == null || isExact) return false
    val distance = if (sense == ObjectiveSense.MINIMIZE) arithmetic.subtract(incumbent, bound)
    else arithmetic.subtract(bound, incumbent)
    val zero = arithmetic.rational(BigFraction.ZERO)
    if (arithmetic.compare(distance, zero) < 0) return false
    val magnitude = if (arithmetic.compare(incumbent, zero) < 0) arithmetic.negate(incumbent) else incumbent
    val floor = arithmetic.rational(absolute.fraction())
    val scaled = arithmetic.multiply(arithmetic.rational(relative.fraction()), magnitude)
    val allowance = if (arithmetic.compare(floor, scaled) >= 0) floor else scaled
    return arithmetic.compare(distance, allowance) <= 0
}
