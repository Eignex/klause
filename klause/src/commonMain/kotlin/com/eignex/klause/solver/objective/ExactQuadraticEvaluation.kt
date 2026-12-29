package com.eignex.klause.solver.objective

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.util.AlgebraicReal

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
