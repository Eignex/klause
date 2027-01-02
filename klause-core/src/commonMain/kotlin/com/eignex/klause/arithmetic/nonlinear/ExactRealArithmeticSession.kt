package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.work.ArithmeticInterrupted
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class RealCertificationUnavailable : RuntimeException()

@InternalKlauseApi
class RealDomainInvalid : RuntimeException()

// Answers `withheld` when a stop, a resource limit or a missing certificate keeps `block` from its own answer.
@InternalKlauseApi
inline fun <T> certifiedOr(withheld: T, block: () -> T): T = try {
    block()
} catch (_: ArithmeticInterrupted) {
    withheld
} catch (_: ArithmeticResourceLimit) {
    withheld
} catch (_: RealCertificationUnavailable) {
    withheld
}

// Answers `invalid` when an argument lies outside its function's domain.
@InternalKlauseApi
inline fun <T> certifiedOr(withheld: T, invalid: T, block: () -> T): T = try {
    certifiedOr(withheld, block)
} catch (_: RealDomainInvalid) {
    invalid
}

@InternalKlauseApi
interface ExactRealArithmeticSession {
    val rationals: ExactRationalArithmetic
    fun rational(value: BigFraction): ExactRealValue
    fun scalar(value: AlgebraicReal): ExactRealValue
    fun pi(): ExactRealValue
    fun function(function: ExactRealFunction, argument: ExactRealValue): ExactRealValue
    fun add(values: List<ExactRealValue>): ExactRealValue
    fun multiply(values: List<ExactRealValue>): ExactRealValue
    fun power(value: ExactRealValue, exponent: Int): ExactRealValue
    fun negate(value: ExactRealValue): ExactRealValue
    fun reciprocalAlgebraic(value: AlgebraicReal): ExactRealValue
    fun compare(left: ExactRealValue, right: ExactRealValue, maximumTerms: Int? = null): Int?
    fun enclose(value: ExactRealValue, terms: Int): RationalEnclosure

    @InternalKlauseApi
    companion object {
        const val MAX_ENCLOSURE_TERMS: Int = (Int.MAX_VALUE - 1) / 2
    }
}
