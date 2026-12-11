package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactSimplexBound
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
import kotlin.math.abs

private val NEGATIVE_UNIT = bigIntOf(-1L)

internal class ProbeReconstructionMatrix(
    private val reuseRetainedAdmission: Boolean = false,
    val observeInput: Boolean = false,
) {
    private var columns: List<List<Pair<Int, BigFraction>>>? = null
    private var entries = 0
    private var bits = 0
    private var scale: BigInt? = null

    fun reuse(matrix: ExactLpReconstructionMatrix, meter: ReconstructionMeter): Boolean {
        val owned = columns === matrix.columns
        if (!owned && !reuseRetainedAdmission) return false
        val entryCount = if (owned) entries else matrix.entries
        val maximumBits = if (owned) bits else matrix.maximumBits
        meter.poll()
        meter.require(entryCount <= meter.limits.maxEntries, ReconstructionDecline.DIMENSION)
        meter.admitFixedBits(maximumBits)
        if (!owned) remember(matrix.columns, entryCount, maximumBits)
        return true
    }

    fun remember(matrix: List<List<Pair<Int, BigFraction>>>, entries: Int, maximumBits: Int) {
        if (columns !== matrix) scale = null
        columns = matrix
        this.entries = entries
        bits = maximumBits
    }

    fun coefficientsFitLong(matrix: List<List<Pair<Int, BigFraction>>>): Boolean = columns === matrix && bits <= 63

    fun coefficientScale(matrix: List<List<Pair<Int, BigFraction>>>, meter: ReconstructionMeter): BigInt {
        if (columns === matrix) scale?.let { return meter.integer(it) }
        val denominators = hashSetOf<BigInt>()
        var result = BIG_ONE
        meter.storage(96L)
        for (column in matrix) {
            for ((_, value) in column) {
                meter.step()
                if (value.den != BIG_ONE && denominators.add(value.den)) {
                    meter.storage(48L)
                    result = extendScale(result, value.den, meter)
                }
            }
        }
        if (columns === matrix) scale = result
        return result
    }
}

// A common positive scale lets each reduced-cost dot product stay integral until a bound contributes.
internal fun scaledProbeBound(
    authority: ReconstructionAuthority, multiplier: List<BigFraction>, selected: MutableList<ExactSimplexBound>?,
): BigFraction? {
    val meter = authority.meter
    val coefficientScale = authority.probeCoefficientScale()
    var dualScale = BIG_ONE
    for (value in multiplier) dualScale = extendScale(dualScale, value.den, meter)
    var divisor = meter.integer(coefficientScale * dualScale)
    for (cost in authority.costs) divisor = extendScale(divisor, cost.den, meter)
    val weights = ScaledProbeWeights(multiplier, divisor, meter)
    val wide = if (authority.probeCoefficientsFitLong()) weights.wideColumns(coefficientScale) else null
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
        val wideDot = wide?.negativeDot(entries)
        val reduced = when {
            wideDot == null -> weights.reduced(cost, entries)
            cost.isZero -> null
            else -> meter.integer(weights.costNumerator(cost) + wideDot.toScaledBigInt())
        }
        val sign = reduced?.signum() ?: checkNotNull(wideDot).scaledSign()
        if (sign == 0) continue
        val upper = sign < 0
        val bounds = authority.bounds[column]
        val side = if (upper) bounds.upper else bounds.lower
        if (side != null && selected != null) {
            meter.storage(32L)
            selected += ExactSimplexBound(column, upper)
        }
        if (side?.number?.value?.isZero == true) continue
        val numerator = reduced ?: checkNotNull(wideDot).toScaledBigInt()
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

    fun wideColumns(coefficientScale: BigInt): WideProbeColumns? {
        if (meter.limits.maxBits < 128 || coefficientScale.magnitudeBitLength() > 63) return null
        meter.storage(64L + scaled.size * Long.SIZE_BYTES)
        var usable = false
        val narrow = LongArray(scaled.size) { row ->
            meter.step()
            val weight = scaled[row]
            if (weight.isZero()) return@LongArray 0L
            // Each full row weight includes the coefficient scale as a separate exact factor.
            val factored = if (coefficientScale == BIG_ONE) weight else meter.integer(weight / coefficientScale)
            if (factored.magnitudeBitLength() > 63) return@LongArray Long.MIN_VALUE
            usable = true
            factored.toLong()
        }
        return if (usable) WideProbeColumns(coefficientScale.toLong(), narrow, meter) else null
    }

    fun costNumerator(cost: BigFraction): BigInt = meter.integer(meter.integer(divisor / cost.den) * cost.num)

    fun reduced(cost: BigFraction, entries: List<Pair<Int, BigFraction>>): BigInt {
        var reduced = if (cost.isZero) BIG_ZERO else costNumerator(cost)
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
    private val coefficientScale: Long,
    private val weights: LongArray,
    private val meter: ReconstructionMeter,
) {
    private val sum = Int128()

    fun negativeDot(entries: List<Pair<Int, BigFraction>>): Int128? {
        sum.clear()
        for ((row, coefficient) in entries) {
            meter.step()
            val weight = weights[row]
            if (weight == 0L) continue
            if (weight == Long.MIN_VALUE) return null
            val numerator = coefficient.num.toLong()
            val factor = coefficientScale / coefficient.den.toLong()
            if (abs(numerator) > Long.MAX_VALUE / factor) return null
            sum.addProduct(weight, -numerator * factor)
            if (sum.overflow) return null
        }
        return sum
    }
}

private fun Int128.scaledSign(): Int = when {
    hi < 0L -> -1
    hi == 0L && lo == 0L -> 0
    else -> 1
}

private fun Int128.toScaledBigInt(): BigInt = (bigIntOf(hi) shl 64) + bigIntOf(lo.toULong())
