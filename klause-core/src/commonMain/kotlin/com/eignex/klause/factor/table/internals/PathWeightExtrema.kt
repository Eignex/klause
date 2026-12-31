package com.eignex.klause.factor.table.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus

// The least and greatest path weight of each state of a layered diagram, grown edge by edge from the seeded states.
// WidePathWeightExtrema takes over when a weight leaves `Long`.
@InternalKlauseApi
class PathWeightExtrema(private val sizes: IntArray) {
    private val reached = Array(sizes.size) { BooleanArray(sizes[it]) }
    private val min = Array(sizes.size) { LongArray(sizes[it]) }
    private val max = Array(sizes.size) { LongArray(sizes[it]) }

    fun seed(layer: Int, state: Int) {
        reached[layer][state] = true
    }

    fun size(layer: Int): Int = sizes[layer]

    fun reaches(layer: Int, state: Int): Boolean = reached[layer][state]

    fun min(layer: Int, state: Int): Long = min[layer][state]

    fun max(layer: Int, state: Int): Long = max[layer][state]

    // Continues the paths of one state over an edge of [weight]. False when a sum leaves `Long`.
    fun extend(layer: Int, state: Int, weight: Long, toLayer: Int, toState: Int): Boolean {
        val lo = addExactOrNull(min[layer][state], weight) ?: return false
        val hi = addExactOrNull(max[layer][state], weight) ?: return false
        if (!reached[toLayer][toState]) {
            reached[toLayer][toState] = true
            min[toLayer][toState] = lo
            max[toLayer][toState] = hi
        } else {
            if (lo < min[toLayer][toState]) min[toLayer][toState] = lo
            if (hi > max[toLayer][toState]) max[toLayer][toState] = hi
        }
        return true
    }

    // The extremes over the reached ones of [states], or null when none is.
    inline fun rangeOver(layer: Int, states: IntArray, poll: () -> Unit): PathWeightRange.Narrow? {
        var found = false
        var lo = 0L
        var hi = 0L
        for (s in states) {
            poll()
            if (s !in 0 until size(layer) || !reaches(layer, s)) continue
            if (!found || min(layer, s) < lo) lo = min(layer, s)
            if (!found || max(layer, s) > hi) hi = max(layer, s)
            found = true
        }
        return if (found) PathWeightRange.Narrow(lo, hi) else null
    }
}

@InternalKlauseApi
class WidePathWeightExtrema(private val sizes: IntArray) {
    private val min = Array(sizes.size) { arrayOfNulls<BigInt>(sizes[it]) }
    private val max = Array(sizes.size) { arrayOfNulls<BigInt>(sizes[it]) }

    fun seed(layer: Int, state: Int) {
        min[layer][state] = BIG_ZERO
        max[layer][state] = BIG_ZERO
    }

    fun size(layer: Int): Int = sizes[layer]

    fun reaches(layer: Int, state: Int): Boolean = min[layer][state] != null

    fun min(layer: Int, state: Int): BigInt = checkNotNull(min[layer][state])

    fun max(layer: Int, state: Int): BigInt = checkNotNull(max[layer][state])

    fun extend(layer: Int, state: Int, weight: Long, toLayer: Int, toState: Int) {
        val wide = bigIntOf(weight)
        val lo = min(layer, state) + wide
        val hi = max(layer, state) + wide
        val previousMin = min[toLayer][toState]
        if (previousMin == null || lo < previousMin) min[toLayer][toState] = lo
        val previousMax = max[toLayer][toState]
        if (previousMax == null || hi > previousMax) max[toLayer][toState] = hi
    }

    inline fun rangeOver(layer: Int, states: IntArray, poll: () -> Unit): PathWeightRange.Wide? {
        var lo: BigInt? = null
        var hi: BigInt? = null
        for (s in states) {
            poll()
            if (s !in 0 until size(layer) || !reaches(layer, s)) continue
            if (lo == null || min(layer, s) < lo) lo = min(layer, s)
            if (hi == null || max(layer, s) > hi) hi = max(layer, s)
        }
        return if (lo != null && hi != null) PathWeightRange.Wide(lo, hi) else null
    }
}

@InternalKlauseApi
sealed class PathWeightRange {
    abstract val wideMin: BigInt
    abstract val wideMax: BigInt

    @InternalKlauseApi
    class Narrow(val min: Long, val max: Long) : PathWeightRange() {
        override val wideMin: BigInt get() = bigIntOf(min)
        override val wideMax: BigInt get() = bigIntOf(max)
    }

    @InternalKlauseApi
    class Wide(val min: BigInt, val max: BigInt) : PathWeightRange() {
        override val wideMin: BigInt get() = min
        override val wideMax: BigInt get() = max
    }
}
