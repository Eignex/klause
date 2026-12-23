package com.eignex.klause.lp

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times

// Every activity of a row over integer columns is a multiple of its coefficients' common factor. Dividing by the
// factor and moving each side inward to an integer keeps every integer point of the row.
internal class IntegerRowRounding(terms: ExactOrderedTerms) {
    private val scale = terms.commonFactor().reciprocal()
    private val terms = if (scale == BigFraction.ONE) terms else
        ExactOrderedTerms(terms.columns, terms.coefficients.map { it * scale })

    // `direction` is read only for a `≠`. An equality the factor does not divide leaves two crossed rows.
    fun rowsInto(rows: MutableList<ExactRationalInequality>, comparison: ExactComparison, direction: LinearOp?) {
        val bound = comparison.bound * scale
        val disequality = comparison.op == LinearOp.NE
        val op = if (disequality) requireNotNull(direction) { "integer disequality direction is missing" } else
            comparison.op
        val open = disequality || (comparison.strict && op != LinearOp.EQ)
        if (op != LinearOp.GE) {
            rows += terms.row(if (open) bound.ceil() - BigFraction.ONE else bound.floor(), strict = false)
        }
        if (op != LinearOp.LE) {
            val lower = if (open) bound.floor() + BigFraction.ONE else bound.ceil()
            rows += terms.negatedRow(lower.negated(), strict = false)
        }
    }
}

// A row without terms has activity zero, which every factor divides.
private fun ExactOrderedTerms.commonFactor(): BigFraction {
    if (isEmpty()) return BigFraction.ONE
    var denominator = BIG_ONE
    for (coefficient in coefficients) denominator = denominator / denominator.gcd(coefficient.den) * coefficient.den
    var factor = BIG_ZERO
    for (coefficient in coefficients) {
        factor = factor.gcd((coefficient * BigFraction.of(denominator, BIG_ONE)).num.abs())
    }
    return BigFraction.of(factor, denominator)
}
