package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BigFraction

internal class RealDifferencePathScratch(size: Int) {
    val longDistVal = LongArray(size)
    val longDistEps = LongArray(size)
    val exactDistVal = Array(size) { BigFraction.ZERO }
    val exactDistEps = LongArray(size)
    val predecessor = IntArray(size)
    private val reached = IntArray(size)
    private val settled = IntArray(size)
    private val needed = IntArray(size)
    val longHeap = RealLongInfHeap(size)
    val exactHeap = RealExactInfHeap(size)
    var origin = -1
        private set
    var completion = DifferencePathCompletion.Declined
    var exactMode = false
    private var stamp = 0

    fun begin(source: Int, endpoints: IntIndexedCollection, exact: Boolean, stop: ExecutionControl): Int {
        val accounting = stop.accounting
        completion = DifferencePathCompletion.Declined
        exactMode = exact
        if (stamp == Int.MAX_VALUE) {
            accounting?.charge(reached.size * 3L)
            reached.fill(0)
            settled.fill(0)
            needed.fill(0)
            stamp = 0
        }
        stamp++
        origin = source
        var pending = 0
        for (i in 0 until endpoints.size) {
            val node = endpoints[i]
            accounting?.charge(1)
            if (needed[node] == stamp) continue
            needed[node] = stamp
            pending++
        }
        predecessor[source] = -1
        reached[source] = stamp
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

    fun settle(node: Int): Boolean {
        settled[node] = stamp
        return needed[node] == stamp
    }

    fun settled(node: Int): Boolean = settled[node] == stamp
    fun reached(node: Int): Boolean = reached[node] == stamp
    fun reach(node: Int) {
        reached[node] = stamp
    }

    @Suppress("ReturnCount")
    fun pathTo(node: Int, source: IntArray, stop: ExecutionControl = ExecutionControl.Never): IntArray? {
        if (completion != DifferencePathCompletion.Completed || !settled(node)) return null
        val accounting = stop.accounting
        accounting?.charge(predecessor.size.toLong())
        if (stop()) return null
        val path = IntArrayList()
        var current = node
        while (current != origin) {
            accounting?.charge(1)
            if (stop() || path.size >= predecessor.size) return null
            val edge = predecessor[current]
            if (edge !in source.indices) return null
            path.add(edge)
            current = source[edge]
        }
        accounting?.charge(path.size.toLong())
        return if (stop()) null else path.toIntArray()
    }
}

// Indexed binary min-heap over lexicographic `(Long, Long)` keys `(value, strictOffset)`.
internal class RealLongInfHeap(capacity: Int) {
    private val heap = IntArray(capacity)
    private val pos = IntArray(capacity) { -1 }
    private val keyVal = LongArray(capacity)
    private val keyEps = LongArray(capacity)
    private var size = 0

    fun isEmpty(): Boolean = size == 0

    fun clear(stop: ExecutionControl = ExecutionControl.Never) {
        stop.charge(size.toLong())
        for (i in 0 until size) pos[heap[i]] = -1
        size = 0
    }

    fun push(id: Int, value: Long, eps: Long, stop: ExecutionControl = ExecutionControl.Never) {
        val p = pos[id]
        if (p >= 0 && compareInfLong(value, eps, keyVal[id], keyEps[id]) >= 0) return
        val accounting = if (stop === ExecutionControl.Never) null else stop.accounting
        if (p >= 0) {
            keyVal[id] = value
            keyEps[id] = eps
            siftUp(p, accounting)
            return
        }
        keyVal[id] = value
        keyEps[id] = eps
        heap[size] = id
        pos[id] = size
        size++
        siftUp(size - 1, accounting)
    }

    fun pop(stop: ExecutionControl = ExecutionControl.Never): Int {
        val top = heap[0]
        pos[top] = -1
        size--
        if (size > 0) {
            heap[0] = heap[size]
            pos[heap[0]] = 0
            siftDown(0, if (stop === ExecutionControl.Never) null else stop.accounting)
        }
        return top
    }

    private fun siftUp(start: Int, accounting: WorkMeter?) = siftHeapUp(
        start,
        { a, b ->
            val ia = heap[a]
            val ib = heap[b]
            compareInfLong(keyVal[ia], keyEps[ia], keyVal[ib], keyEps[ib]) < 0
        },
        { a, b -> swap(a, b) },
    ) { accounting?.charge(1) }

    private fun siftDown(start: Int, accounting: WorkMeter?) = siftHeapDown(
        start,
        size,
        { a, b ->
            val ia = heap[a]
            val ib = heap[b]
            compareInfLong(keyVal[ia], keyEps[ia], keyVal[ib], keyEps[ib]) < 0
        },
        { a, b -> swap(a, b) },
    ) { accounting?.charge(1) }

    private fun swap(a: Int, b: Int) {
        val x = heap[a]
        val y = heap[b]
        heap[a] = y
        heap[b] = x
        pos[y] = a
        pos[x] = b
    }
}

// Indexed binary min-heap over lexicographic `(BigFraction, Long)` keys `(value, strictOffset)`.
internal class RealExactInfHeap(capacity: Int) {
    private val heap = IntArray(capacity)
    private val pos = IntArray(capacity) { -1 }
    private val keyVal = Array(capacity) { BigFraction.ZERO }
    private val keyEps = LongArray(capacity)
    private var size = 0

    fun isEmpty(): Boolean = size == 0

    fun clear(stop: ExecutionControl = ExecutionControl.Never) {
        stop.charge(size.toLong())
        for (i in 0 until size) pos[heap[i]] = -1
        size = 0
    }

    fun push(id: Int, value: BigFraction, eps: Long, stop: ExecutionControl = ExecutionControl.Never) {
        val p = pos[id]
        if (p >= 0 && compareInfExact(value, eps, keyVal[id], keyEps[id]) >= 0) return
        val accounting = if (stop === ExecutionControl.Never) null else stop.accounting
        if (p >= 0) {
            keyVal[id] = value
            keyEps[id] = eps
            siftUp(p, accounting)
            return
        }
        keyVal[id] = value
        keyEps[id] = eps
        heap[size] = id
        pos[id] = size
        size++
        siftUp(size - 1, accounting)
    }

    fun pop(stop: ExecutionControl = ExecutionControl.Never): Int {
        val top = heap[0]
        pos[top] = -1
        size--
        if (size > 0) {
            heap[0] = heap[size]
            pos[heap[0]] = 0
            siftDown(0, if (stop === ExecutionControl.Never) null else stop.accounting)
        }
        return top
    }

    private fun siftUp(start: Int, accounting: WorkMeter?) = siftHeapUp(
        start,
        { a, b ->
            val ia = heap[a]
            val ib = heap[b]
            compareInfExact(keyVal[ia], keyEps[ia], keyVal[ib], keyEps[ib]) < 0
        },
        { a, b -> swap(a, b) },
    ) { accounting?.charge(1) }

    private fun siftDown(start: Int, accounting: WorkMeter?) = siftHeapDown(
        start,
        size,
        { a, b ->
            val ia = heap[a]
            val ib = heap[b]
            compareInfExact(keyVal[ia], keyEps[ia], keyVal[ib], keyEps[ib]) < 0
        },
        { a, b -> swap(a, b) },
    ) { accounting?.charge(1) }

    private fun swap(a: Int, b: Int) {
        val x = heap[a]
        val y = heap[b]
        heap[a] = y
        heap[b] = x
        pos[y] = a
        pos[x] = b
    }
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
