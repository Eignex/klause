package com.eignex.klause.localsearch.factor.scheduling.internals

import kotlin.math.max
import kotlin.math.min

// Visits only the symmetric difference of the old and new footprints, so a one-step shift touches two slots
// regardless of duration.
private inline fun forEachStartShift(
    oldStart: Long,
    newStart: Long,
    d: Long,
    onRemove: (from: Long, to: Long) -> Unit,
    onAdd: (from: Long, to: Long) -> Unit,
) {
    val overlapLo = max(oldStart, newStart)
    val overlapHi = min(oldStart + d, newStart + d)
    if (overlapLo >= overlapHi) {
        onRemove(oldStart, oldStart + d)
        onAdd(newStart, newStart + d)
    } else {
        onRemove(oldStart, overlapLo)
        onRemove(overlapHi, oldStart + d)
        onAdd(newStart, overlapLo)
        onAdd(overlapHi, newStart + d)
    }
}

private inline fun CumulativeLsState.loadDelta(
    from: Long,
    to: Long,
    load: Long,
    update: (slot: Int, value: Long) -> Unit,
): Long {
    val capacity = cap
    var delta = 0L
    for (t in slot(from) until slot(to)) {
        val old = usage[t]
        val new = old + load
        update(t, new)
        delta += max(0L, new - capacity) - max(0L, old - capacity)
    }
    return delta
}

private fun simulateLoad(ls: CumulativeLsState, from: Long, to: Long, load: Long): Long =
    ls.loadDelta(from, to, load) { _, _ -> }

private fun applyLoad(ls: CumulativeLsState, from: Long, to: Long, load: Long) {
    ls.overage += ls.loadDelta(from, to, load) { t, value -> ls.usage[t] = value }
}

private fun CumulativeLsState.slot(time: Long): Int = (time - tLow).coerceIn(0L, usage.size.toLong()).toInt()

/** Overage change of moving a task start from [oldStart] to [newStart], without applying it. */
fun simulateCumulativeStartDelta(ls: CumulativeLsState, oldStart: Long, newStart: Long, d: Long, r: Long): Long {
    var delta = 0L
    forEachStartShift(
        oldStart,
        newStart,
        d,
        onRemove = { from, to -> delta += simulateLoad(ls, from, to, -r) },
        onAdd = { from, to -> delta += simulateLoad(ls, from, to, r) },
    )
    return delta
}

/** Applies a start-time shift from [oldStart] to [newStart] (duration [d], resource [r]) in place. */
fun applyCumulativeStartDelta(ls: CumulativeLsState, oldStart: Long, newStart: Long, d: Long, r: Long) {
    forEachStartShift(
        oldStart,
        newStart,
        d,
        onRemove = { from, to -> applyLoad(ls, from, to, -r) },
        onAdd = { from, to -> applyLoad(ls, from, to, r) },
    )
}

/** Overage Δ of duration change [s,s+oldD) → [s,s+newD) at constant r. */
fun simulateCumulativeDurDelta(ls: CumulativeLsState, s: Long, oldD: Long, newD: Long, r: Long): Long {
    if (r <= 0 || oldD == newD) return 0
    return if (newD > oldD) simulateLoad(ls, s + oldD, s + newD, r) else simulateLoad(ls, s + newD, s + oldD, -r)
}

/** Applies a duration change from [oldD] to [newD] at fixed start [s] and resource [r] in place. */
fun applyCumulativeDurDelta(ls: CumulativeLsState, s: Long, oldD: Long, newD: Long, r: Long) {
    if (r <= 0 || oldD == newD) return
    if (newD > oldD) applyLoad(ls, s + oldD, s + newD, r) else applyLoad(ls, s + newD, s + oldD, -r)
}

/** Overage Δ of resource change r → r' over fixed interval [s, s+d). */
fun simulateCumulativeResDelta(ls: CumulativeLsState, s: Long, d: Long, oldR: Long, newR: Long): Long =
    if (d <= 0 || oldR == newR) 0 else simulateLoad(ls, s, s + d, newR - oldR)

/** Applies a resource change from [oldR] to [newR] over fixed interval [s, s+d) in place. */
fun applyCumulativeResDelta(ls: CumulativeLsState, s: Long, d: Long, oldR: Long, newR: Long) {
    if (d > 0 && oldR != newR) applyLoad(ls, s, s + d, newR - oldR)
}

internal fun cumulativeOverage(usage: LongArray, cap: Long): Long {
    var overage = 0L
    for (u in usage) if (u > cap) overage += u - cap
    return overage
}

/** Overage Δ when capacity changes; full O(horizon) rescan. */
fun cumulativeCapacityDelta(ls: CumulativeLsState, newCap: Long): Long =
    if (newCap == ls.cap) 0L else cumulativeOverage(ls.usage, newCap) - ls.overage

/** Applies a capacity change to [newCap] in place; rescans the usage array to recompute overage. */
fun applyCumulativeCapacityDelta(ls: CumulativeLsState, newCap: Long) {
    ls.overage += cumulativeCapacityDelta(ls, newCap)
    ls.cap = newCap
}

// Moves one task's footprint in place. Only a move that keeps the load shifts the symmetric difference; any other
// removes the old footprint and adds the new one.
@Suppress("NOTHING_TO_INLINE") // Avoid a forwarding call for every task a swap grades.
internal inline fun applyCumulativeFootprintMove(
    ls: CumulativeLsState,
    oldStart: Long,
    newStart: Long,
    oldDuration: Long,
    newDuration: Long,
    oldResource: Long,
    newResource: Long,
) {
    if (oldDuration == newDuration && oldResource == newResource) {
        if (oldDuration > 0L && oldResource > 0L) {
            applyCumulativeStartDelta(ls, oldStart, newStart, oldDuration, oldResource)
        }
    } else {
        if (oldResource > 0L) applyCumulativeResDelta(ls, oldStart, oldDuration, oldResource, 0L)
        if (newResource > 0L) applyCumulativeResDelta(ls, newStart, newDuration, 0L, newResource)
    }
}
