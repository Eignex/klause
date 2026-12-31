package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.semantic
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

@InternalKlauseApi
fun QuadraticSourceBuilder.integerPower(base: Int, exponent: BigInt, stop: ExecutionControl): Int? {
    var power = base
    var remaining = exponent
    var result: Int? = null
    while (!remaining.isZero()) {
        if (stop.stoppedAfter()) return null
        if ((remaining.toLong() and 1L) != 0L) result = result?.let { product(it, power) } ?: power
        remaining = remaining shr 1
        if (!remaining.isZero()) power = product(power, power)
    }
    return requireNotNull(result)
}

@InternalKlauseApi
fun QuadraticSourceBuilder.positiveRationalPower(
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

@InternalKlauseApi
fun QuadraticSourceBuilder.logarithmicDeclarationPower(base: Int, exponent: BigFraction): Int? {
    val roots = exponent.denominatorBitLength() - 1
    // The full logarithmic graph needs at most seven links, including the zero case.
    if (roots <= 7 || exponent.den != (BIG_ONE shl roots) ||
        exponent.toDoubleExactOrNull() == null
    ) return null
    val declaration = numericalDeclaration(base)
    val lower = declaration.lower ?: return null
    val upper = declaration.upper ?: return null
    val coefficient = exponent.semantic()
    fun positivePower(argument: Int): Int {
        val scaled = affine(listOf(LinearSourceTerm(logarithm(argument), coefficient)), SemanticRational.ZERO)
        return exponential(scaled)
    }
    val containsZero = lower <= SemanticRational.ZERO && upper >= SemanticRational.ZERO
    if (exponent.signum() < 0 || !containsZero) return positivePower(base)
    // At zero the logarithm takes a dummy positive argument and the power has its closed endpoint.
    val isZero = LinearSourcePredicate.Comparison(
        LinearSourcePredicate.Affine(listOf(LinearSourceTerm(base, SemanticRational.ONE)), BigFraction.ZERO),
        PolynomialRelation.EQ,
    )
    val condition = LinearSourceExtension.Logical(listOf(isZero), 0)
    val safe = selection(condition, affine(emptyList(), SemanticRational.ONE), base)
    return selection(condition, affine(emptyList(), SemanticRational.ZERO), positivePower(safe))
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
        if (stop.stoppedAfter()) return null
        root = principalRoot(root)
        val doubled = remainder shl 1
        if (doubled >= denominator) result = result?.let { product(it, root) } ?: root
        remainder = doubled % denominator
    }
    return requireNotNull(result)
}
