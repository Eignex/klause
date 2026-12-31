package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.funded

// Charges nominal work skipped by retired or unchanged columns without polling inside the inner cell loop.
internal fun chargeTableWork(state: PropagationState, units: Long) {
    if (units <= 0L) return
    val room = state.workLimit - state.work
    if (units <= room && units <= Int.MAX_VALUE.toLong()) {
        state.finiteWork.check(units.toInt())
        state.work += units
        return
    }
    chargeTableWorkSlow(state, units)
}

private fun chargeTableWorkSlow(state: PropagationState, units: Long) {
    var remaining = units
    while (remaining > 0L) {
        val room = state.workLimit - state.work
        if (room <= 0L) throw FinitePropagationInterrupted()
        val step = minOf(remaining, room)
        val chunk = minOf(step, Int.MAX_VALUE.toLong()).toInt()
        state.finiteWork.check(chunk)
        state.work += chunk
        remaining -= chunk
        if (remaining > 0L) throw FinitePropagationInterrupted()
    }
}

internal suspend fun SequenceScope<Boolean?>.chargeTableWorkFunded(state: PropagationState, units: Long) {
    var remaining = units
    while (remaining > 0L) {
        val room = (state.workLimit - state.work).coerceAtLeast(0L)
        if (room == 0L) {
            yield(null)
            continue
        }
        val step = minOf(remaining, room)
        val chunk = minOf(step, Int.MAX_VALUE.toLong()).toInt()
        try {
            state.finiteWork.check(chunk)
        } catch (_: FinitePropagationInterrupted) {
            yield(null)
            continue
        }
        state.work += chunk
        remaining -= chunk
        if (remaining > 0L) yield(null)
    }
}

internal suspend fun SequenceScope<Boolean?>.supportsFunded(
    cache: TableGroupCache,
    state: PropagationState,
): ExtensionalSupportIndex? = cache.supportsWith {
    funded { state.checkFiniteWork() }
    !cache.isPrepared
}

// The lowest set bit of the first `words` words, or -1 when they are empty.
internal inline fun firstSetBit(bits: LongArray, words: Int, poll: () -> Unit): Int {
    for (w in 0 until words) {
        poll()
        if (bits[w] != 0L) return (w shl 6) + bits[w].countTrailingZeroBits()
    }
    return -1
}

internal fun firstSetBit(state: PropagationState, bits: LongArray, words: Int): Int =
    firstSetBit(bits, words) { state.checkFiniteWork() }

// The highest set bit of the first `words` words, or -1 when they are empty.
internal inline fun lastSetBit(bits: LongArray, words: Int, poll: () -> Unit): Int {
    for (w in words - 1 downTo 0) {
        poll()
        if (bits[w] != 0L) return (w shl 6) + (63 - bits[w].countLeadingZeroBits())
    }
    return -1
}

internal fun lastSetBit(state: PropagationState, bits: LongArray, words: Int): Int =
    lastSetBit(bits, words) { state.checkFiniteWork() }

// Visits the positions of `seq` whose variable is in `dirty`; a variable may occupy several.
internal inline fun forEachDirtyPosition(
    state: PropagationState,
    seq: IntArray,
    dirty: IntArray,
    visit: (Int) -> Unit,
) {
    for (i in seq.indices) {
        state.checkFiniteWork()
        val v = seq[i]
        for (d in dirty) {
            state.checkFiniteWork()
            if (d == v) {
                visit(i)
                break
            }
        }
    }
}
