package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong

private val NEGATIVE_UNIT = bigIntOf(-1L)

// A common positive scale lets each reduced-cost dot product stay integral until a bound contributes.
internal fun scaledProbeBound(authority: ReconstructionAuthority, multiplier: List<BigFraction>): BigFraction? {
    val meter = authority.meter
    var divisor = authority.probeCoefficientScale()
    var dualScale = BIG_ONE
    for (value in multiplier) dualScale = extendScale(dualScale, value.den, meter)
    divisor = meter.integer(divisor * dualScale)
    for (cost in authority.costs) divisor = extendScale(divisor, cost.den, meter)
    val weights = ScaledProbeWeights(multiplier, divisor, meter)
    val wide = if (authority.probeCoefficientsFitLong()) weights.wideColumns() else null
    var value = authority.constant
    for (row in multiplier.indices) {
        meter.step()
        val rhs = authority.rhs[row]
        if (!multiplier[row].isZero && !rhs.isZero) {
            value = meter.fraction(value + meter.fraction(multiplier[row] * rhs))
        }
    }
    for (column in 0 until authority.size) {
        meter.step()
        val cost = authority.costs[column]
        val entries = authority.matrix[column]
        val wideReduced = wide?.reduced(cost, entries)
        val reduced = if (wideReduced == null) weights.reduced(cost, entries) else null
        val sign = wideReduced?.scaledSign() ?: checkNotNull(reduced).signum()
        if (sign == 0) continue
        val upper = sign < 0
        val bounds = authority.bounds[column]
        val side = if (upper) bounds.upper else bounds.lower
        if (side?.number?.value?.isZero == true) continue
        val numerator = reduced ?: checkNotNull(wideReduced).toScaledBigInt()
        val residual = meter.fraction(BigFraction.of(numerator, divisor))
        if (side == null) {
            meter.dualRejection = ReconstructionDualRejection(column, upper, residual)
            return null
        }
        value = meter.fraction(value + meter.fraction(residual * side.number.value))
    }
    meter.step(2L)
    if (authority.scale != BigFraction.ONE) {
        value = meter.fraction(value * meter.fraction(authority.scale.reciprocal()))
    }
    return if (authority.external.isZero) value else meter.fraction(value + authority.external)
}

internal fun extendScale(scale: BigInt, denominator: BigInt, meter: ReconstructionMeter): BigInt {
    meter.step()
    if (denominator == BIG_ONE || denominator == scale) return scale
    val gcd = meter.integer(scale.gcd(denominator))
    if (gcd == denominator) return scale
    return meter.integer(meter.integer(scale / gcd) * denominator)
}

private class ScaledProbeWeights(
    multipliers: List<BigFraction>,
    private val divisor: BigInt,
    private val meter: ReconstructionMeter,
) {
    private val scaled: List<BigInt>
    private val factors: Array<MutableMap<BigInt, BigInt>?>

    init {
        meter.storage(64L + multipliers.size * 16L)
        scaled = multipliers.map {
            meter.step()
            if (it.isZero) BIG_ZERO else meter.integer(meter.integer(divisor / it.den) * it.num)
        }
        factors = arrayOfNulls(multipliers.size)
    }

    fun wideColumns(): WideProbeColumns? {
        if (meter.limits.maxBits < 128 || divisor.magnitudeBitLength() > 63) return null
        for (weight in scaled) {
            meter.step()
            if (weight.magnitudeBitLength() > 63) return null
        }
        meter.storage(64L + scaled.size * Long.SIZE_BYTES)
        return WideProbeColumns(divisor.toLong(), LongArray(scaled.size) { scaled[it].toLong() }, meter)
    }

    fun reduced(cost: BigFraction, entries: List<Pair<Int, BigFraction>>): BigInt {
        var reduced = if (cost.isZero) BIG_ZERO else meter.integer(
            meter.integer(divisor / cost.den) * cost.num,
        )
        for ((row, coefficient) in entries) {
            meter.step()
            val weight = get(row, coefficient.den)
            if (weight.isZero()) continue
            val next = when (coefficient.num) {
                BIG_ONE -> reduced - weight
                NEGATIVE_UNIT -> reduced + weight
                else -> reduced - meter.integer(weight * coefficient.num)
            }
            reduced = meter.integer(next)
        }
        return reduced
    }

    private fun get(row: Int, denominator: BigInt): BigInt {
        val weight = scaled[row]
        if (weight.isZero() || denominator == BIG_ONE) return weight
        val known = factors[row] ?: mutableMapOf<BigInt, BigInt>().also {
            meter.storage(96L)
            factors[row] = it
        }
        return known.getOrPut(denominator) {
            meter.storage(64L)
            meter.integer(weight / denominator)
        }
    }
}

private class WideProbeColumns(
    private val divisor: Long,
    private val weights: LongArray,
    private val meter: ReconstructionMeter,
) {
    private val sum = Int128()

    fun reduced(cost: BigFraction, entries: List<Pair<Int, BigFraction>>): Int128? {
        sum.clear()
        if (!cost.isZero) {
            meter.step()
            if (cost.num.magnitudeBitLength() > 63) return null
            sum.addProduct(divisor / cost.den.toLong(), cost.num.toLong())
        }
        for ((row, coefficient) in entries) {
            meter.step()
            val weight = weights[row]
            if (weight == 0L) continue
            // The common scale includes separate factors for coefficient and multiplier denominators.
            sum.addProduct(weight / coefficient.den.toLong(), -coefficient.num.toLong())
            if (sum.overflow) return null
        }
        meter.wideProbeColumns++
        return sum
    }
}

private fun Int128.scaledSign(): Int = when {
    hi < 0L -> -1
    hi == 0L && lo == 0L -> 0
    else -> 1
}

private fun Int128.toScaledBigInt(): BigInt = (bigIntOf(hi) shl 64) + bigIntOf(lo.toULong())
