package com.eignex.klause.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times

// Roots of nonnegative integers. `step` runs once per bisection and once per bit of an exponent.

// `base^exponent` for a nonnegative base, or null when it exceeds [limit].
@Suppress("ReturnCount")
@InternalKlauseApi
fun powerWithin(base: BigInt, exponent: Int, limit: BigInt, step: () -> Unit): BigInt? {
    if (base.isZero()) return BIG_ZERO
    if (base == BIG_ONE) return if (BIG_ONE <= limit) BIG_ONE else null
    if (exponent == 1) return if (base <= limit) base else null
    return powerBySquaring(base, BIG_ONE, exponent, step) { a, b ->
        if (a > limit / b) return null
        a * b
    }
}

// The greatest integer whose power is at most [value].
@InternalKlauseApi
fun floorRoot(value: BigInt, degree: Int, step: () -> Unit): BigInt {
    if (value.isZero() || value == BIG_ONE || degree == 1) return value
    var lo = BIG_ONE
    var hi = BIG_ONE shl (value.magnitudeBitLength() + degree - 1) / degree
    while (lo + BIG_ONE < hi) {
        step()
        val mid = (lo + hi) shr 1
        if (powerWithin(mid, degree, value, step) != null) lo = mid else hi = mid
    }
    return lo
}

// The least integer whose power is at least [value].
internal fun ceilRoot(value: BigInt, degree: Int, step: () -> Unit): BigInt {
    val floor = floorRoot(value, degree, step)
    return if (powerWithin(floor, degree, value, step) == value) floor else floor + BIG_ONE
}
