package com.eignex.klause.localsearch

import com.eignex.klause.ir.IntDomain

// The widest window holds at most Int.MAX_VALUE values, so value-indexing sources and invariants stay in an Int span.
private const val WINDOW_RADIUS: Long = (1L shl 30) - 1

// A wide domain would send value-walking moves through more values than an Int counts, so it is searched through
// a window centred on its value nearest zero. The window keeps the domain's holes; searching it only narrows where
// local search looks, so a solution outside it is missed, never misreported.
internal fun searchWindow(domain: IntDomain): IntDomain {
    if (isNarrow(domain)) return domain
    val anchor = domain.clamp(0L)
    val lo = if ((anchor - domain.min).toULong() > WINDOW_RADIUS.toULong()) anchor - WINDOW_RADIUS else domain.min
    val hi = if ((domain.max - anchor).toULong() > WINDOW_RADIUS.toULong()) anchor + WINDOW_RADIUS else domain.max
    return domain.withMinAtLeast(lo).withMaxAtMost(hi)
}

internal fun searchWindows(domains: Array<IntDomain>): Array<IntDomain> {
    if (domains.all(::isNarrow)) return domains
    return Array(domains.size) { searchWindow(domains[it]) }
}

// Schedules favour early starts, so the window opens at the domain's minimum.
internal fun scheduleWindow(domain: IntDomain, window: Long = LocalSearchTuning.DEFAULT.scheduleWindow): IntDomain {
    if (isNarrow(domain)) return domain
    val offset = window - 1L
    if (domain.min > Long.MAX_VALUE - offset) return domain
    val hi = domain.min + offset
    return if (domain.max <= hi) domain else domain.withMaxAtMost(hi)
}

internal fun isNarrow(domain: IntDomain): Boolean =
    domain.min >= Int.MIN_VALUE.toLong() && domain.max <= Int.MAX_VALUE.toLong() && domain.spanOrNull() != null
