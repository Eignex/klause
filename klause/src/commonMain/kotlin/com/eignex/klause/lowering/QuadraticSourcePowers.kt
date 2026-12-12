package com.eignex.klause.lowering

import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal fun QuadraticSourceBuilder.integerPower(base: Int, exponent: BigInt, stop: ExecutionControl): Int? {
    var power = base
    var remaining = exponent
    var result: Int? = null
    while (!remaining.isZero()) {
        stop.charge(1L)
        if (stop()) return null
        if ((remaining.toLong() and 1L) != 0L) result = result?.let { product(it, power) } ?: power
        remaining = remaining shr 1
        if (!remaining.isZero()) power = product(power, power)
    }
    return requireNotNull(result)
}

internal fun QuadraticSourceBuilder.positiveRationalPower(
    base: Int,
    numerator: BigInt,
    denominator: BigInt,
    stop: ExecutionControl,
): Int? {
    if (denominator == BIG_ONE) return integerPower(base, numerator, stop)
    val denominatorBit = denominator.magnitudeBitLength() - 1
    if (denominator == (BIG_ONE shl denominatorBit)) {
        return dyadicPower(base, numerator, denominator, stop)
    }
    val expected = realColumn()
    constrain(expected, lower = SemanticRational.ZERO)
    val basePower = integerPower(base, numerator, stop) ?: return null
    val resultPower = integerPower(expected, denominator, stop) ?: return null
    equate(basePower, resultPower)
    return expected
}

private fun QuadraticSourceBuilder.dyadicPower(
    base: Int,
    numerator: BigInt,
    denominator: BigInt,
    stop: ExecutionControl,
): Int? {
    val integral = numerator / denominator
    var result = if (integral.isZero()) null else integerPower(base, integral, stop) ?: return null
    var root = base
    var remainder = numerator % denominator
    // Fractional binary digits share a ladder of principal roots, avoiding large intermediate powers.
    while (!remainder.isZero()) {
        stop.charge(1L)
        if (stop()) return null
        root = principalRoot(root)
        val doubled = remainder shl 1
        if (doubled >= denominator) result = result?.let { product(it, root) } ?: root
        remainder = doubled % denominator
    }
    return requireNotNull(result)
}
