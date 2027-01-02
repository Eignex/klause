package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.polynomialExpression
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction

internal fun QuadraticObjectiveSpec.polynomialFor(finite: Sample): PolynomialExpression {
    fun coordinate(variable: QuadraticVariable): PolynomialExpression = when (variable) {
        is QuadraticVariable.Bool -> PolynomialExpression.Constant.of(
            if (finite.boolValue(variable.id.index)) BIG_ONE else BIG_ZERO,
        )
        is QuadraticVariable.Int -> PolynomialExpression.Constant.of(finite.exactIntValue(variable.id.index))
        is QuadraticVariable.Real -> PolynomialExpression.Variable(variable.id)
    }
    return polynomialExpression(coordinate = ::coordinate)
}

internal fun QuadraticObjectiveSpec.evaluateExact(sample: Sample, arithmetic: AlgebraicArithmetic): AlgebraicReal =
    evaluateExact(arithmetic) { variable ->
        when (variable) {
            is QuadraticVariable.Bool -> arithmetic.rational(
                if (sample.boolValue(variable.id.index)) BigFraction.ONE else BigFraction.ZERO,
            )
            is QuadraticVariable.Int -> arithmetic.rational(
                BigFraction.ofInteger(sample.exactIntValue(variable.id.index)),
            )
            is QuadraticVariable.Real -> sample.algebraicReals?.get(variable.id.index)
                ?: arithmetic.rational(requireNotNull(sample.exactReals?.get(variable.id.index)) {
                    "quadratic objective evaluation requires an exact real witness"
                })
        }
    }
