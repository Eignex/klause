package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.times

// A polynomial multiplied by the common denominator of its coefficients, with its constant kept apart.
internal class IntegerForm(
    val constant: BigInt,
    val terms: List<Pair<Monomial, BigInt>>,
    val denominator: BigInt,
) {
    // The greatest common divisor of the non-constant coefficients.
    fun content(arithmetic: PolynomialArithmetic): BigInt {
        var content = BIG_ZERO
        for ((_, coeff) in terms) {
            arithmetic.step()
            if (content != BIG_ONE) content = content.gcd(coeff.abs())
        }
        return content
    }
}

internal fun Polynomial.isPureInteger(integerCoordinates: Set<Int>, arithmetic: PolynomialArithmetic): Boolean {
    for (variable in variables) {
        arithmetic.step()
        if (variable !in integerCoordinates) return false
    }
    return true
}

internal fun Polynomial.integerForm(arithmetic: PolynomialArithmetic): IntegerForm =
    checkNotNull(integerForm(arithmetic, Int.MAX_VALUE))

// Answers null once the denominator or a scaled coefficient is wider than [maxBits].
internal fun Polynomial.integerForm(arithmetic: PolynomialArithmetic, maxBits: Int): IntegerForm? {
    var lcm = BIG_ONE
    for (term in terms) {
        arithmetic.step()
        val den = term.coefficient.den
        if (den != BIG_ONE) {
            lcm = lcm.lcm(den)
            if (lcm.magnitudeBitLength() > maxBits) return null
        }
    }
    var constant = BIG_ZERO
    val nonConst = ArrayList<Pair<Monomial, BigInt>>(terms.size)
    for (term in terms) {
        arithmetic.step()
        val value = term.coefficient
        val coeff = if (lcm == value.den) value.num else value.num * (lcm / value.den)
        if (coeff.magnitudeBitLength() > maxBits) return null
        if (term.monomial == Monomial.ONE) {
            constant = coeff
        } else if (!coeff.isZero()) {
            nonConst.add(term.monomial to coeff)
        }
    }
    return IntegerForm(constant, nonConst, lcm)
}
