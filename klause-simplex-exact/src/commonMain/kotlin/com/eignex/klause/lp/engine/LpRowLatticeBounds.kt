package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.RowGcds
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

internal fun rowLatticeBounds(
    state: LpExactState,
    row: Int,
    terms: List<LpRowBoundTerm>,
    ordinary: List<LpRowBound>,
    meter: MixedCertificateMeter,
): List<LpRowBound> {
    if (state.model.n + row >= state.baseModel.numVars) return emptyList()
    val logical = state.model.column(state.model.n + row).bounds
    val lower = logical.lower ?: return emptyList()
    val upper = logical.upper ?: return emptyList()
    if (lower.strict || upper.strict || lower.premises != null || upper.premises != null ||
        lower.number.value != upper.number.value || logical != state.baseModel.column(state.model.n + row).bounds
    ) return emptyList()
    for (term in terms) {
        meter.step()
        val bounds = state.model.column(term.column).bounds
        if (bounds.lower == null || bounds.upper == null) return emptyList()
    }
    meter.reserve(terms.size.toLong() * 32L + 256L)
    val integers = ArrayList<LpRowBoundTerm>()
    var rhs = meter.add(state.model.rhs(row).value, lower.number.value.negated())
    var realMinimum = BigFraction.ZERO
    var realMaximum = BigFraction.ZERO
    var minimumStrict = false
    var maximumStrict = false
    for (term in terms) {
        meter.step()
        if (term.column >= state.model.n) continue
        val column = state.model.column(term.column)
        val lo = column.bounds.lower ?: return emptyList()
        val hi = column.bounds.upper ?: return emptyList()
        if (column.integral) {
            val coefficient = term.integerCoefficient ?: return emptyList()
            if (coefficient == Long.MIN_VALUE) return emptyList()
            integers.add(term)
            if (!column.origin.value.isZero) {
                rhs = meter.add(rhs, meter.multiply(term.coefficient, column.origin.value))
            }
        } else {
            val positive = term.coefficient.signum() > 0
            val minimizing = if (positive) lo else hi
            val maximizing = if (positive) hi else lo
            realMinimum = meter.add(realMinimum, meter.multiply(term.coefficient, minimizing.number.value))
            realMaximum = meter.add(realMaximum, meter.multiply(term.coefficient, maximizing.number.value))
            minimumStrict = minimumStrict || minimizing.strict
            maximumStrict = maximumStrict || maximizing.strict
        }
    }
    if (integers.size < 2) return emptyList()
    meter.reserve(256L)
    val rangeLower = integerEndpoint(meter.add(rhs, realMaximum.negated()), maximumStrict, false) ?: return emptyList()
    val rangeUpper = integerEndpoint(meter.add(rhs, realMinimum.negated()), minimumStrict, true) ?: return emptyList()
    meter.reserve((integers.size.toLong() + 1L) * 16L + 192L)
    val gcds = RowGcds.of(integers.size, coefficient = { index ->
        abs(checkNotNull(integers[index].integerCoefficient))
    }) { left, right ->
        rowGcd(left, right, meter)
    }
    val completed = ArrayList<LpRowBound>()
    var ordinaryByColumn: MutableIntObjectMap<OrdinaryColumnBounds>? = null
    for ((index, term) in integers.withIndex()) {
        meter.step()
        val gcd = gcds.excluding(index) { left, right -> rowGcd(left, right, meter) }
        if (gcd == 0L || (gcd == 1L && rangeLower <= rangeUpper)) continue
        if (rangeLower <= rangeUpper &&
            !meter.less(meter.add(BigFraction.ofLong(rangeUpper), BigFraction.ofLong(rangeLower).negated()),
                BigFraction.ofLong(gcd - 1L))
        ) continue
        if (ordinaryByColumn == null && ordinary.isNotEmpty()) {
            ordinaryByColumn = indexOrdinaryBounds(ordinary, meter)
        }
        val interval = targetInterval(state, term.column, ordinaryByColumn?.get(term.column), meter) ?: continue
        if (interval.first > interval.last) continue
        val coefficient = checkNotNull(term.integerCoefficient)
        val (first, last) = if (rangeLower > rangeUpper) {
            null to null
        } else {
            val g = bigIntOf(gcd)
            val allowedLower = bigIntOf(positiveRemainder(rangeLower, gcd))
            val length = (bigIntOf(rangeUpper) - bigIntOf(rangeLower)) + BIG_ONE
            val span = bigIntOf(interval.last) - bigIntOf(interval.first)
            val startOffset = minModularOffset(coefficient, interval.first, coefficient, g, allowedLower, length, meter)
            if (startOffset == null || startOffset > span) {
                null to null
            } else {
                val endOffset = checkNotNull(
                    minModularOffset(coefficient, interval.last, -coefficient, g, allowedLower, length, meter),
                )
                (bigIntOf(interval.first) + startOffset).toLongExact() to
                    (bigIntOf(interval.last) - endOffset).toLongExact()
            }
        }
        val lo = first ?: interval.last.takeIf { it != Long.MAX_VALUE }?.plus(1L)
        val hi = last ?: interval.first.takeIf { it != Long.MIN_VALUE }?.minus(1L)
        if (lo != null && lo > interval.first) {
            meter.reserve(160L)
            completed.add(LpRowBound(state, row, term.column, false, BigFraction.ofLong(lo),
                false, true, terms, lattice = true))
        }
        if (hi != null && hi < interval.last) {
            meter.reserve(160L)
            completed.add(LpRowBound(state, row, term.column, true, BigFraction.ofLong(hi),
                false, false, terms, lattice = true))
        }
    }
    return completed
}

private data class RowIntegerInterval(val first: Long, val last: Long)

private class OrdinaryColumnBounds {
    var lower: LpRowBound? = null
    var upper: LpRowBound? = null
    var extra: ArrayList<LpRowBound>? = null

    fun add(bound: LpRowBound) {
        if (bound.upper) {
            if (upper == null) upper = bound else extraList().add(bound)
        } else {
            if (lower == null) lower = bound else extraList().add(bound)
        }
    }

    private fun extraList(): ArrayList<LpRowBound> = extra ?: ArrayList<LpRowBound>().also { extra = it }

    inline fun forEach(action: (LpRowBound) -> Unit) {
        lower?.let(action)
        upper?.let(action)
        extra?.let { list ->
            for (index in list.indices) action(list[index])
        }
    }
}

private fun indexOrdinaryBounds(
    ordinary: List<LpRowBound>,
    meter: MixedCertificateMeter,
): MutableIntObjectMap<OrdinaryColumnBounds> {
    meter.reserve(ordinary.size.toLong() * 32L + 64L)
    val byColumn = MutableIntObjectMap<OrdinaryColumnBounds>(initialCapacity = ordinary.size)
    for (bound in ordinary) {
        meter.step()
        val bucket = byColumn[bound.column] ?: OrdinaryColumnBounds().also {
            meter.reserve(32L)
            byColumn.put(bound.column, it)
        }
        bucket.add(bound)
    }
    return byColumn
}

private fun targetInterval(
    state: LpExactState,
    column: Int,
    ordinary: OrdinaryColumnBounds?,
    meter: MixedCertificateMeter,
): RowIntegerInterval? {
    val source = state.model.column(column)
    val lower = source.bounds.lower ?: return null
    val upper = source.bounds.upper ?: return null
    meter.reserve(256L)
    var first = integerEndpoint(meter.add(lower.number.value, source.origin.value), lower.strict, false) ?: return null
    var last = integerEndpoint(meter.add(upper.number.value, source.origin.value), upper.strict, true) ?: return null
    ordinary?.forEach { bound ->
        meter.step()
        meter.read(bound.value)
        meter.reserve(128L)
        val value = bound.integerBound() ?: return@forEach
        if (bound.upper) last = minOf(last, value) else first = maxOf(first, value)
    }
    meter.reserve(32L)
    return RowIntegerInterval(first, last)
}

@InternalKlauseApi
fun integerEndpoint(value: BigFraction, strict: Boolean, upper: Boolean): Long? = when {
    upper && strict -> value.ceilLongOrNull()?.takeIf { it != Long.MIN_VALUE }?.minus(1L)
    upper -> value.floorLongOrNull()
    strict -> value.floorLongOrNull()?.takeIf { it != Long.MAX_VALUE }?.plus(1L)
    else -> value.ceilLongOrNull()
}

private fun rowGcd(left: Long, right: Long, meter: MixedCertificateMeter): Long {
    var a = left
    var b = right
    while (b != 0L) {
        meter.step()
        val remainder = a % b
        a = b
        b = remainder
    }
    return a
}

private fun positiveRemainder(value: Long, divisor: Long): Long {
    val remainder = value % divisor
    return if (remainder < 0L) remainder + divisor else remainder
}

private fun positiveMod(value: BigInt, modulus: BigInt): BigInt {
    val remainder = value.remainderOf(modulus)
    return if (remainder.signum() < 0) remainder + modulus else remainder
}

// Smallest t >= 0 with (coefficient * start + step * t) mod g in [allowedLower, allowedLower + length - 1] (mod g),
// where 1 <= length < g; null if no such t exists.
private fun minModularOffset(
    coefficient: Long,
    start: Long,
    step: Long,
    g: BigInt,
    allowedLower: BigInt,
    length: BigInt,
    meter: MixedCertificateMeter,
): BigInt? {
    meter.step()
    val r0 = positiveMod(bigIntOf(coefficient) * bigIntOf(start), g)
    val s0 = positiveMod(allowedLower - r0, g)
    if (s0.isZero() || s0 + length > g) return BIG_ZERO
    val stepMod = positiveMod(bigIntOf(step), g)
    if (stepMod.isZero()) return null
    val lo = s0
    val hi = s0 + length - BIG_ONE
    val d = stepMod.gcd(g)
    val reducedLo = (lo + d - BIG_ONE) / d
    val reducedHi = hi / d
    if (reducedLo > reducedHi) return null
    return minModRange(stepMod / d, g / d, reducedLo, reducedHi, meter)
}

// Smallest t >= 0 with lo <= (a * t) mod m <= hi, given 0 < a < m and 0 < lo <= hi < m.
private fun minModRange(
    a: BigInt,
    m: BigInt,
    lo: BigInt,
    hi: BigInt,
    meter: MixedCertificateMeter,
): BigInt? {
    meter.step()
    val first = (lo + a - BIG_ONE) / a
    val last = hi / a
    if (first <= last) return first
    val nextA = m.remainderOf(a)
    if (nextA.isZero()) return null
    val nextLo = a - hi.remainderOf(a)
    val nextHi = a - lo.remainderOf(a)
    val k = minModRange(nextA, a, nextLo, nextHi, meter) ?: return null
    return (m * k + lo + a - BIG_ONE) / a
}
