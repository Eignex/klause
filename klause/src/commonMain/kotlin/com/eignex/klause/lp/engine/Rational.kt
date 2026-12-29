package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction

// The denominator is positive.
internal class Rational(val numerator: Long, val denominator: Long) {
    fun fraction(): BigFraction = BigFraction.of(numerator, denominator)
}
