package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.util.numbers.BigFraction

internal class TranscendentalObjectiveQuery(
    private val expression: TranscendentalExpression,
    private val sense: ObjectiveSense,
    val incumbent: TranscendentalWitness?,
) {
    private val cutoff = incumbent?.let { requireNotNull(it.objectiveValue) }

    fun cutoffFormula(): TranscendentalFormula? = cutoff?.let { value ->
        TranscendentalFormula.Atom(
            expression,
            if (sense == ObjectiveSense.MINIMIZE) PolynomialRelation.LT else PolynomialRelation.GT,
            TranscendentalExpression.Constant(PolynomialExpression.Constant.of(value.num, value.den)),
        )
    }

    fun checkedValue(check: TranscendentalSourceCheck, arithmetic: ExactRealArithmetic): BigFraction? {
        val exact = check.evaluate(expression)
        val value = exact.rational ?: return null
        if (cutoff == null) return value
        val comparison = arithmetic.compare(exact, arithmetic.rational(cutoff)) ?: return null
        return value.takeIf { if (sense == ObjectiveSense.MINIMIZE) comparison < 0 else comparison > 0 }
    }

    companion object {
        const val INTERPOLATION_STEPS = 8
    }
}
