package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BigFraction

internal class RealDifferencePathScratch(size: Int) : DifferencePathTree(size) {
    val longDistVal = LongArray(size)
    val longDistEps = LongArray(size)
    val exactDistVal = Array(size) { BigFraction.ZERO }
    val exactDistEps = LongArray(size)
    val longHeap = RealLongInfHeap(size)
    val exactHeap = RealExactInfHeap(size)
    var exactMode = false

    fun begin(source: Int, endpoints: IntIndexedCollection, exact: Boolean, stop: ExecutionControl): Int {
        exactMode = exact
        val pending = plant(source, endpoints, stop)
        if (exact) {
            exactHeap.clear(stop)
            exactDistVal[source] = BigFraction.ZERO
            exactDistEps[source] = 0L
            exactHeap.push(source, BigFraction.ZERO, 0L, stop)
        } else {
            longHeap.clear(stop)
            longDistVal[source] = 0L
            longDistEps[source] = 0L
            longHeap.push(source, 0L, 0L, stop)
        }
        return pending
    }
}

// Indexed binary min-heap over lexicographic `(Long, Long)` keys `(value, strictOffset)`.
internal class RealLongInfHeap(capacity: Int) : DifferenceNodeHeap(capacity) {
    private val keyVal = LongArray(capacity)
    private val keyEps = LongArray(capacity)

    fun push(id: Int, value: Long, eps: Long, stop: ExecutionControl) {
        if (pos[id] >= 0 && compareInfLong(value, eps, keyVal[id], keyEps[id]) >= 0) return
        keyVal[id] = value
        keyEps[id] = eps
        place(id, stop) { a, b -> compareInfLong(keyVal[a], keyEps[a], keyVal[b], keyEps[b]) < 0 }
    }

    fun pop(stop: ExecutionControl): Int =
        take(stop) { a, b -> compareInfLong(keyVal[a], keyEps[a], keyVal[b], keyEps[b]) < 0 }
}

// Indexed binary min-heap over lexicographic `(BigFraction, Long)` keys `(value, strictOffset)`.
internal class RealExactInfHeap(capacity: Int) : DifferenceNodeHeap(capacity) {
    private val keyVal = Array(capacity) { BigFraction.ZERO }
    private val keyEps = LongArray(capacity)

    fun push(id: Int, value: BigFraction, eps: Long, stop: ExecutionControl) {
        if (pos[id] >= 0 && compareInfExact(value, eps, keyVal[id], keyEps[id]) >= 0) return
        keyVal[id] = value
        keyEps[id] = eps
        place(id, stop) { a, b -> compareInfExact(keyVal[a], keyEps[a], keyVal[b], keyEps[b]) < 0 }
    }

    fun pop(stop: ExecutionControl): Int =
        take(stop) { a, b -> compareInfExact(keyVal[a], keyEps[a], keyVal[b], keyEps[b]) < 0 }
}

internal fun compareInfLong(aVal: Long, aEps: Long, bVal: Long, bEps: Long): Int =
    if (aVal != bVal) aVal.compareTo(bVal) else aEps.compareTo(bEps)

internal fun isNegativeInfLong(value: Long, eps: Long): Boolean = value < 0L || (value == 0L && eps < 0L)

internal fun compareInfExact(aVal: BigFraction, aEps: Long, bVal: BigFraction, bEps: Long): Int {
    val cmp = aVal.compareTo(bVal)
    return if (cmp != 0) cmp else aEps.compareTo(bEps)
}

internal fun isNegativeInfExact(value: BigFraction, eps: Long): Boolean {
    val sign = value.signum()
    return sign < 0 || (sign == 0 && eps < 0L)
}
