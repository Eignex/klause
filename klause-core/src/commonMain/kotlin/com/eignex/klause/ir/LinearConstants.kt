package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf

/** Coefficients and right-hand side of a [LinearRow], at their declared exact width. */
sealed interface LinearConstants

/** Integral constants, including values outside the 64-bit range. */
sealed interface IntegralConstants : LinearConstants {
    /** Exact coefficient of term [k]. */
    fun exactCoeff(k: Int): BigInt

    /** Exact right-hand side. */
    val exactBound: BigInt
}

/** Constants representable in 64-bit integer arithmetic. */
class IntegerConstants(
    /** Coefficients in row order. */
    val coefficients: LongConstList,
    /** Right-hand side. */
    val bound: Long,
) : IntegralConstants {
    /** Coefficient of term [k]. */
    fun coeff(k: Int): Long = coefficients.at(k)

    /** Coefficients materialised for array consumers. */
    val coeffs: LongArray get() = coefficients.toLongArray()

    /** Largest absolute coefficient, saturating at [Long.MAX_VALUE]. */
    val maxAbsCoeff: Long get() = coefficients.maxAbs

    override fun exactCoeff(k: Int): BigInt = bigIntOf(coeff(k))
    override val exactBound: BigInt get() = bigIntOf(bound)
}

/** Integral constants requiring arbitrary precision. */
class WideConstants(
    /** Coefficients in row order. */
    val coefficients: WideConsts,
    /** Exact right-hand side. */
    val bound: BigInt,
) : IntegralConstants {
    override fun exactCoeff(k: Int): BigInt = coefficients.at(k)
    override val exactBound: BigInt get() = bound

    // Colour refinement keys a row once per incident column every round, and decimal conversion of a wide
    // value costs far more than the rest of the key, so each value is converted once.
    @InternalKlauseApi
    val keyDigits: Array<LongArray> by lazy {
        Array(coefficients.size + 1) { i -> digitCodes(if (i == 0) bound else coefficients.at(i - 1)) }
    }
}

@InternalKlauseApi
fun digitCodes(value: BigInt): LongArray {
    val digits = value.toString()
    return LongArray(digits.length) { digits[it].code.toLong() }
}

@InternalKlauseApi
fun intDigitCodes(value: BigInt): IntArray {
    val digits = value.toString()
    return IntArray(digits.length) { digits[it].code }
}

/** Finite double constants, interpreted as their exact rational values. */
class RealConstants(
    /** Coefficients of discrete terms, in row order before the real terms. */
    val intCoefficients: RealConsts,
    /** Coefficients of real terms, in row order after the discrete terms. */
    val realCoefficients: RealConsts,
    /** Right-hand side. */
    val bound: Double,
    /** Whether the comparison excludes equality. */
    val strict: Boolean,
) : LinearConstants {
    @InternalKlauseApi
    fun coefficientsAt(index: Int): RealConsts =
        if (index < intCoefficients.size) intCoefficients else realCoefficients

    @InternalKlauseApi
    fun localIndex(index: Int): Int = if (index < intCoefficients.size) index else index - intCoefficients.size

    @InternalKlauseApi
    val sourceSize: Int get() = intCoefficients.sourceSize + realCoefficients.sourceSize

    // Visits the written binary64 coefficients that term [index] sums, in source order.
    @InternalKlauseApi
    inline fun forEachSource(index: Int, visit: (Double) -> Unit) {
        val coefficients = coefficientsAt(index)
        val local = localIndex(index)
        for (position in coefficients.sourceStart(local) until coefficients.sourceStart(local + 1)) {
            visit(coefficients.sourceAt(position))
        }
    }

    @InternalKlauseApi
    fun exactCoeff(index: Int): BigFraction? = coefficientsAt(index).exactAt(localIndex(index))
}
