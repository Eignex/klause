package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.funded

internal suspend fun SequenceScope<Boolean?>.supportsFunded(
    cache: TableGroupCache,
    state: PropagationState,
): ExtensionalSupportIndex? = cache.supportsWith {
    funded { state.checkFiniteWork() }
    !cache.isPrepared
}

internal inline fun setBitRange(bits: LongArray, first: Int, last: Int, poll: () -> Unit) {
    val firstWord = first ushr 6
    val lastWord = last ushr 6
    val firstMask = -1L shl (first and 63)
    val lastMask = -1L ushr (63 - (last and 63))
    if (firstWord == lastWord) {
        bits[firstWord] = bits[firstWord] or (firstMask and lastMask)
    } else {
        bits[firstWord] = bits[firstWord] or firstMask
        for (word in firstWord + 1 until lastWord) {
            poll()
            bits[word] = -1L
        }
        bits[lastWord] = bits[lastWord] or lastMask
    }
}

internal fun setBitRange(state: PropagationState, bits: LongArray, first: Int, last: Int) =
    setBitRange(bits, first, last) { state.checkFiniteWork() }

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
