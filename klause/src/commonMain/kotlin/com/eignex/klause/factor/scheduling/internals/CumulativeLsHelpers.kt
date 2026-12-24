package com.eignex.klause.factor.scheduling.internals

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

// Overage change of adding [load] to every slot of the times `[from, to)`, without applying it.
private fun simulateLoad(ls: CumulativeLsState, from: Long, to: Long, load: Long): Long {
    val cap = ls.cap
    val usage = ls.usage
    var delta = 0L
    for (t in ls.slot(from) until ls.slot(to)) {
        val u = usage[t]
        delta += max(0L, u + load - cap) - max(0L, u - cap)
    }
    return delta
}

private fun applyLoad(ls: CumulativeLsState, from: Long, to: Long, load: Long) {
    val cap = ls.cap
    val usage = ls.usage
    var delta = 0L
    for (t in ls.slot(from) until ls.slot(to)) {
        val u = usage[t]
        val nu = u + load
        usage[t] = nu
        delta += max(0L, nu - cap) - max(0L, u - cap)
    }
    ls.overage += delta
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

/** Overage Δ when capacity changes; full O(horizon) rescan. */
fun cumulativeCapacityDelta(ls: CumulativeLsState, newCap: Long): Long {
    val usage = ls.usage
    val oldCap = ls.cap
    if (newCap == oldCap) return 0
    var newOv = 0L
    for (u in usage) if (u > newCap) newOv += u - newCap
    return newOv - ls.overage
}

/** Applies a capacity change to [newCap] in place; rescans the usage array to recompute overage. */
fun applyCumulativeCapacityDelta(ls: CumulativeLsState, newCap: Long) {
    if (newCap == ls.cap) return
    var newOv = 0L
    for (u in ls.usage) if (u > newCap) newOv += u - newCap
    ls.cap = newCap
    ls.overage = newOv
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
