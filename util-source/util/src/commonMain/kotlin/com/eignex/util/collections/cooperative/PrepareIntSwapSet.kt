package com.eignex.util.collections.cooperative

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntSwapSet

/**
 * Allocate an empty set, yielding null between allocation and initialization steps.
 * Initialization visits at most [batch] positions per step; the final value is the set.
 * [capacity] must be non-negative and [batch] positive.
 */
fun prepareIntSwapSet(capacity: Int, batch: Int): Sequence<IntSwapSet?> =
    prepareIntSwapSet(capacity, batch, initialElements = capacity)

/**
 * Prepare an empty set for IDs in `0 until capacity` with an initial reservation of
 * [initialElements] member slots and a minimum reservation of eight slots. The element
 * list grows with insertions up to [capacity]. Position initialization visits at most
 * [batch] slots per step. [initialElements] must be in `0..capacity`.
 */
fun prepareIntSwapSet(capacity: Int, batch: Int, initialElements: Int): Sequence<IntSwapSet?> = sequence {
    require(capacity >= 0 && batch > 0)
    require(initialElements in 0..capacity)
    val elements = IntArrayList(initialElements.coerceAtLeast(8))
    yield(null)
    val position = IntArray(capacity)
    yield(null)
    for (from in 0 until capacity step batch) {
        position.fill(-1, from, from + minOf(batch, capacity - from))
        yield(null)
    }
    yield(IntSwapSet(elements, position))
}
