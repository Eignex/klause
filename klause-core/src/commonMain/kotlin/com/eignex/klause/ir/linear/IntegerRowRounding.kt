package com.eignex.klause.ir.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.commonRowDenominator
import com.eignex.klause.util.rows.rowDivisor
import com.eignex.klause.util.rows.scaledRowCoefficient
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun BigFraction.integerUpperBound(strict: Boolean): BigFraction = if (strict) ceil() - BigFraction.ONE else floor()

@InternalKlauseApi
fun BigFraction.integerLowerBound(strict: Boolean): BigFraction = if (strict) floor() + BigFraction.ONE else ceil()

// Every activity of a row over integer columns is a multiple of its coefficients' common factor. Dividing by the
// factor and moving each side inward to an integer keeps every integer point of the row.
@InternalKlauseApi
class IntegerRowRounding(terms: ExactOrderedTerms) {
    val scale: BigFraction = terms.commonFactor().reciprocal()
    val terms: ExactOrderedTerms = if (scale == BigFraction.ONE) terms else
        ExactOrderedTerms(terms.columns, terms.coefficients.map { it * scale })

    // `direction` is read only for a `≠`. An equality the factor does not divide leaves two crossed rows.
    fun rowsInto(rows: MutableList<ExactRationalInequality>, comparison: ExactComparison, direction: LinearOp?) {
        val bound = comparison.bound * scale
        val op = comparison.resolvedSide(direction)
        val open = comparison.op == LinearOp.NE || (comparison.strict && op != LinearOp.EQ)
        if (op != LinearOp.GE) {
            rows += terms.row(bound.integerUpperBound(open), strict = false)
        }
        if (op != LinearOp.LE) {
            val lower = bound.integerLowerBound(open)
            rows += terms.negatedRow(lower.negated(), strict = false)
        }
    }
}

// A row without terms has activity zero, which every factor divides.
private fun ExactOrderedTerms.commonFactor(): BigFraction {
    if (isEmpty()) return BigFraction.ONE
    val denominator = checkNotNull(commonRowDenominator(coefficients))
    return BigFraction.of(rowDivisor(coefficients, { it.scaledRowCoefficient(denominator) }), denominator)
}
