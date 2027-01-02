package com.eignex.klause.ir.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.sortedRowTerms
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.signum

internal fun ExactOrderedTerms.row(bound: BigFraction, strict: Boolean): ExactRationalInequality =
    ExactRationalInequality(columns, coefficients, bound, strict)

@InternalKlauseApi
fun ExactOrderedTerms.negatedRow(bound: BigFraction, strict: Boolean): ExactRationalInequality =
    ExactRationalInequality(columns, negated().coefficients, bound, strict)

@InternalKlauseApi
fun exactRow(
    terms: Map<Int, BigFraction>,
    bound: BigFraction,
    strict: Boolean = false,
): ExactRationalInequality {
    val (columns, coefficients) = sortedRowTerms(terms, BigFraction::isZero)
    return ExactRationalInequality(columns, coefficients.asList(), bound, strict)
}

@InternalKlauseApi
fun exactColumnLower(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.MINUS_ONE), bound.negated())

@InternalKlauseApi
fun exactColumnUpper(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.ONE), bound)

@InternalKlauseApi
fun BigInt.asFraction(): BigFraction = when {
    isZero() -> BigFraction.ZERO
    magnitudeBitLength() == 1 -> if (signum() > 0) BigFraction.ONE else BigFraction.MINUS_ONE
    else -> BigFraction.ofInteger(this)
}

// Every finite double is exactly a fraction.
@InternalKlauseApi
fun Double.asFraction(): BigFraction = requireNotNull(BigFraction.ofDouble(this))

@InternalKlauseApi
fun MutableMap<Int, BigFraction>.add(column: Int, value: BigFraction) {
    val sum = (this[column] ?: BigFraction.ZERO) + value
    if (sum.isZero) remove(column) else this[column] = sum
}
