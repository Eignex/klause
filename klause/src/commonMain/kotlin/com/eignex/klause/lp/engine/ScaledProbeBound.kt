package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times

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
        var reduced = if (cost.isZero) BIG_ZERO else meter.integer(
            meter.integer(divisor / cost.den) * cost.num,
        )
        for ((row, coefficient) in authority.matrix[column]) {
            meter.step()
            val weight = weights.get(row, coefficient.den)
            if (weight.isZero()) continue
            val next = when (coefficient.num) {
                BIG_ONE -> reduced - weight
                NEGATIVE_UNIT -> reduced + weight
                else -> reduced - meter.integer(weight * coefficient.num)
            }
            reduced = meter.integer(next)
        }
        if (reduced.isZero()) continue
        val upper = reduced.signum() < 0
        val bounds = authority.bounds[column]
        val side = (if (upper) bounds.upper else bounds.lower) ?: run {
            val residual = meter.fraction(BigFraction.of(reduced, divisor))
            meter.dualRejection = ReconstructionDualRejection(column, upper, residual)
            return null
        }
        if (!side.number.value.isZero) {
            val residual = meter.fraction(BigFraction.of(reduced, divisor))
            value = meter.fraction(value + meter.fraction(residual * side.number.value))
        }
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
    multipliers: List<BigFraction>, divisor: BigInt, private val meter: ReconstructionMeter,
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

    fun get(row: Int, denominator: BigInt): BigInt {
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
