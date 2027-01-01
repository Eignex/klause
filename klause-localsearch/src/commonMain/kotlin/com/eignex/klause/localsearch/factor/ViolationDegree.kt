package com.eignex.klause.localsearch.factor

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.NonChannelingInvariant
import kotlin.math.ceil

internal const val DEFAULT_VIOLATION_SOFT_CAP: Int = 16

// Exact up to softCap, then a log tail so a few large violations cannot drown out many small ones.
@InternalKlauseApi
fun compressViolation(raw: Long, softCap: Int): Int {
    if (raw <= 0L) return 0
    val cap = softCap.coerceAtLeast(0).toLong()
    if (raw <= cap) return raw.toInt()
    val extra = raw - cap // ≥ 1
    val bits = Long.SIZE_BITS - extra.countLeadingZeroBits() // bit length of extra = ⌊log2(extra)⌋ + 1
    return minOf(cap + bits, Int.MAX_VALUE.toLong()).toInt()
}

// The degree of a positive real excess counted in whole units, of which any excess costs at least one.
internal fun compressExcess(excess: Double, unit: Double, softCap: Int): Int =
    compressViolation(maxOf(1L, ceil(excess / unit).toLong()), softCap)

// The degree change when a factor's raw violation moves from [before] to [after].
internal fun LocalSearchState.violationChange(before: Long, after: Long): Int =
    compressViolation(after, violationSoftCap) - compressViolation(before, violationSoftCap)

// Keeps its raw violation in the factor's integer payload.
internal abstract class CountedInvariant : NonChannelingInvariant {
    final override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] > 0

    final override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(state.intPayload[factorId].toLong(), state.violationSoftCap)
}
