package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.times

@InternalKlauseApi
inline fun commonRowDenominator(
    values: Iterable<BigFraction>,
    before: (BigInt, BigFraction) -> Unit = { _, _ -> },
    accept: (BigInt) -> Boolean = { true },
): BigInt? {
    var denominator = BIG_ONE
    for (value in values) {
        before(denominator, value)
        denominator = denominator.lcm(value.den)
        if (!accept(denominator)) return null
    }
    return denominator
}

@InternalKlauseApi
fun BigFraction.scaledRowCoefficient(denominator: BigInt): BigInt = num * (denominator / den)

@InternalKlauseApi
inline fun <T> rowDivisor(
    values: Iterable<T>,
    coefficient: (T) -> BigInt,
    before: (BigInt, BigInt) -> Unit = { _, _ -> },
): BigInt {
    var divisor = BIG_ZERO
    for (value in values) {
        val integral = coefficient(value)
        before(divisor, integral)
        divisor = divisor.gcd(integral)
    }
    return divisor
}
