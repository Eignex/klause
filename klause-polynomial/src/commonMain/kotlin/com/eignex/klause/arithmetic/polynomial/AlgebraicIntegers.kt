package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

@InternalKlauseApi
fun AlgebraicArithmetic.ceilInteger(value: AlgebraicReal): BigInt {
    arithmetic.step()
    value.rational?.let { return it.ceilInteger() }
    var lower = value.lowerBound.ceilInteger()
    var upper = value.upperBound.ceilInteger()
    while (lower < upper) {
        arithmetic.step()
        val middle = BigFraction.of(lower + upper, BIG_TWO).floorInteger()
        if (compare(value, rational(BigFraction.ofInteger(middle))) <= 0) upper = middle
        else lower = middle + BIG_ONE
    }
    return lower
}

@InternalKlauseApi
fun AlgebraicArithmetic.exactInteger(value: AlgebraicReal): BigInt? {
    val ceiling = ceilInteger(value)
    return if (compare(value, rational(BigFraction.ofInteger(ceiling))) == 0) ceiling else null
}

// Null when the root is irrational, or when evaluating a candidate would exceed the size allowance.
internal fun AlgebraicArithmetic.recognizeExactRational(value: AlgebraicReal): BigFraction? =
    arithmetic.execution.operation {
        arithmetic.step()
        value.rational ?: rationalCandidateDenominator(value)?.let { rationalOnGrid(value, it) }
    }

// By Gauss's lemma, the common denominator of the monic coefficients is the leading coefficient of the primitive
// integer polynomial, so it clears the denominator of every rational root.
private fun AlgebraicArithmetic.rationalCandidateDenominator(value: AlgebraicReal): BigInt? {
    val defining = value.definingPolynomial
    if (defining.degree > MAX_RATIONAL_CANDIDATE_BITS) return null
    val inverse = defining[defining.degree].reciprocal()
    var denominator = BIG_ONE
    defining.forEachCoefficient { _, coefficient ->
        arithmetic.step(coefficient, inverse)
        val factor = (coefficient * inverse).den
        denominator = denominator.lcm(factor)
    }
    val scale = BigFraction.ofInteger(denominator)
    val numeratorBits = maxOf(
        (value.lowerBound * scale).floorInteger().magnitudeBitLength(),
        (value.upperBound * scale).ceilInteger().magnitudeBitLength(),
    )
    val candidateBits = numeratorBits.toLong() + denominator.magnitudeBitLength()
    return denominator.takeIf { candidateBits * defining.degree <= MAX_RATIONAL_CANDIDATE_BITS }
}

private fun AlgebraicArithmetic.rationalOnGrid(value: AlgebraicReal, denominator: BigInt): BigFraction? {
    val scale = BigFraction.ofInteger(denominator)
    var current = value
    while (true) {
        arithmetic.step()
        current.rational?.let { return it }
        val first = (current.lowerBound * scale).floorInteger() + BIG_ONE
        val last = (current.upperBound * scale).ceilInteger() - BIG_ONE
        if (first > last) return null
        val middle = BigFraction.of(first + last, BIG_TWO).floorInteger()
        current = splitAt(current, BigFraction.of(middle, denominator))
    }
}
