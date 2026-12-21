package com.eignex.util.collections

/**
 * Fixed-capacity binary max-heap over integer ids, with O(log n) key updates and removal.
 * [restore] reinserts an id at its cached key, including updates made while absent.
 * Priorities may be infinite but must not be NaN.
 */
class IndexedMaxHeap private constructor(
    /** Maximum number of integer ids, in `0 until capacity`. */
    val capacity: Int,
    initiallyFull: Boolean,
) {

    /** Construct an empty heap with eager storage for arbitrary insertions. */
    constructor(capacity: Int) : this(capacity, initiallyFull = false)

    /** Factories for heaps with a known initial population. */
    companion object {
        /**
         * Construct a full heap in ascending id order with zero priorities. Untouched position and priority
         * pages use the initial layout, so storage grows with edits to the heap.
         */
        fun fullWithZeroKeys(capacity: Int): IndexedMaxHeap = IndexedMaxHeap(capacity, initiallyFull = true)

        /**
         * Construct a full heap with eager, dense storage in O(capacity) time. The layout and tie order
         * match inserting every id in ascending order with the same [key]. For lazy storage and a zero
         * initial key, use [fullWithZeroKeys].
         * @throws IllegalArgumentException if [capacity] is negative or [key] is NaN.
         */
        fun fullWithUniformKey(capacity: Int, key: Double): IndexedMaxHeap {
            require(capacity >= 0)
            require(!key.isNaN()) { "Heap priority must not be NaN" }
            return IndexedMaxHeap(capacity).apply {
                heap.reset()
                pos.reset()
                // Fresh dense keys are +0.0. Preserve an explicitly requested -0.0.
                if (key.toBits() != 0L) keys.reset(key)
                size = capacity
            }
        }
    }

    private val heap = HeapIndices(capacity, initiallyFull, absent = 0) // heap-position → id
    private val pos = HeapIndices(capacity, initiallyFull, absent = -1) // id → heap-position
    private val keys = HeapKeys(capacity, initiallyFull)

    /** Number of live elements. */
    var size: Int = if (initiallyFull) capacity else 0
        private set

    /** Whether [id] is present in the heap. */
    fun contains(id: Int): Boolean = pos[id] >= 0

    /** Return the cached priority of [id], including priorities of absent ids. */
    fun keyOf(id: Int): Double = keys[id]

    /**
     * Insert [id] with [key]. No-op if [id] is already present (use [updateKey] instead).
     * @throws IllegalArgumentException when inserting a NaN priority.
     */
    fun insert(id: Int, key: Double) {
        if (pos[id] >= 0) return
        require(!key.isNaN()) { "Heap priority must not be NaN" }
        keys[id] = key
        heap[size] = id
        pos[id] = size
        size++
        siftUp(size - 1)
    }

    /** Reinsert [id] at its stored key; no-op if already present. */
    fun restore(id: Int) {
        if (pos[id] >= 0) return
        heap[size] = id
        pos[id] = size
        size++
        siftUp(size - 1)
    }

    /**
     * Change [id]'s cached key, updating heap order if the id is present.
     * @throws IllegalArgumentException when [newKey] is NaN.
     */
    fun updateKey(id: Int, newKey: Double) {
        require(!newKey.isNaN()) { "Heap priority must not be NaN" }
        val old = keys[id]
        keys[id] = newKey
        val p = pos[id]
        if (p < 0) return
        if (newKey > old) {
            siftUp(p)
        } else if (newKey < old) {
            siftDown(p)
        }
    }

    /** Remove the id with the largest current key and return it. Returns -1 if empty. */
    fun extractMax(): Int {
        if (size == 0) return -1
        val top = heap[0]
        pos[top] = -1
        size--
        if (size > 0) {
            val moved = heap[size]
            heap[0] = moved
            pos[moved] = 0
            siftDown(0)
        }
        return top
    }

    /** Peek the id with the largest current key without removing it. -1 if empty. */
    fun peekMax(): Int = if (size > 0) heap[0] else -1

    /** Remove [id] if present, preserving its cached key for [restore]. */
    fun remove(id: Int) {
        val p = pos[id]
        if (p < 0) return
        pos[id] = -1
        size--
        if (p == size) return
        val moved = heap[size]
        heap[p] = moved
        pos[moved] = p
        // The moved entry might be smaller or larger than its new neighbours; try both.
        siftDown(p)
        siftUp(p)
    }

    /**
     * Scale every cached key by a finite positive [factor].
     * @throws IllegalArgumentException when [factor] is non-finite or not positive.
     */
    fun scaleKeys(factor: Double) {
        require(factor.isFinite() && factor > 0.0) { "scale factor must be finite and positive, got $factor" }
        keys.scale(factor)
    }

    /**
     * Reset every key to [value] and arrange the heap in ascending id order. Requires `size == capacity`.
     * @throws IllegalArgumentException when [value] is NaN or the heap is not full.
     */
    fun resetAllKeysInIdOrder(value: Double) {
        require(size == capacity) {
            "resetAllKeysInIdOrder requires full heap (size=$size, capacity=$capacity)"
        }
        require(!value.isNaN()) { "Heap priority must not be NaN" }
        keys.reset(value)
        heap.reset()
        pos.reset()
    }

    private fun siftUp(start: Int) {
        var i = start
        val id = heap[i]
        val k = keys[id]
        while (i > 0) {
            val parent = (i - 1) ushr 1
            val pid = heap[parent]
            if (keys[pid] >= k) break
            heap[i] = pid
            pos[pid] = i
            i = parent
        }
        heap[i] = id
        pos[id] = i
    }

    private fun siftDown(start: Int) {
        var i = start
        val id = heap[i]
        val k = keys[id]
        val n = size
        while (true) {
            val left = (i shl 1) + 1
            if (left < 0 || left >= n) break
            val right = left + 1
            var pick = left
            var pickKey = keys[heap[left]]
            if (right < n) {
                val rk = keys[heap[right]]
                if (rk > pickKey) {
                    pick = right
                    pickKey = rk
                }
            }
            if (pickKey <= k) break
            val cid = heap[pick]
            heap[i] = cid
            pos[cid] = i
            i = pick
        }
        heap[i] = id
        pos[id] = i
    }
}

private const val HEAP_PAGE_SHIFT = 8
private const val HEAP_PAGE_SIZE = 1 shl HEAP_PAGE_SHIFT
private const val HEAP_PAGE_MASK = HEAP_PAGE_SIZE - 1

private fun heapPageCount(capacity: Int): Int {
    require(capacity >= 0)
    return ((capacity.toLong() + HEAP_PAGE_MASK) ushr HEAP_PAGE_SHIFT).toInt()
}

private fun heapPage(index: Int, capacity: Int): Int {
    if (index !in 0 until capacity) throw IndexOutOfBoundsException("Heap index $index outside capacity $capacity")
    return index ushr HEAP_PAGE_SHIFT
}

private class HeapIndices(private val capacity: Int, implicitIdentity: Boolean, absent: Int) {
    private val dense = if (implicitIdentity) null else IntArray(capacity) { absent }
    private val pages = if (implicitIdentity) arrayOfNulls<IntArray>(heapPageCount(capacity)) else null

    operator fun get(index: Int): Int {
        if (dense != null) return dense[index]
        val page = checkNotNull(pages)[heapPage(index, capacity)] ?: return index
        return index xor page[index and HEAP_PAGE_MASK]
    }

    operator fun set(index: Int, value: Int) {
        if (dense != null) {
            dense[index] = value
            return
        }
        val directory = checkNotNull(pages)
        val pageIndex = heapPage(index, capacity)
        // A zero word represents its own index, including on newly allocated pages.
        val delta = index xor value
        val page = directory[pageIndex] ?: run {
            if (delta == 0) return
            val pageSize = minOf(capacity - pageIndex * HEAP_PAGE_SIZE, HEAP_PAGE_SIZE)
            IntArray(pageSize).also { directory[pageIndex] = it }
        }
        page[index and HEAP_PAGE_MASK] = delta
    }

    fun reset() {
        if (dense != null) {
            for (i in dense.indices) dense[i] = i
        } else {
            checkNotNull(pages).fill(null)
        }
    }
}

private class HeapKeys(private val capacity: Int, paged: Boolean) {
    private val dense = if (paged) null else DoubleArray(capacity)
    private val pages = if (paged) arrayOfNulls<DoubleArray>(heapPageCount(capacity)) else null
    private var defaultKey = 0.0

    operator fun get(index: Int): Double {
        if (dense != null) return dense[index]
        val page = checkNotNull(pages)[heapPage(index, capacity)] ?: return defaultKey
        return page[index and HEAP_PAGE_MASK]
    }

    operator fun set(index: Int, value: Double) {
        if (dense != null) {
            dense[index] = value
            return
        }
        val directory = checkNotNull(pages)
        val pageIndex = heapPage(index, capacity)
        val page = directory[pageIndex] ?: run {
            if (value.toBits() == defaultKey.toBits()) return
            val pageSize = minOf(capacity - pageIndex * HEAP_PAGE_SIZE, HEAP_PAGE_SIZE)
            DoubleArray(pageSize) { defaultKey }.also { directory[pageIndex] = it }
        }
        page[index and HEAP_PAGE_MASK] = value
    }

    fun scale(factor: Double) {
        if (dense != null) {
            for (i in dense.indices) dense[i] *= factor
        } else {
            defaultKey *= factor
            for (page in checkNotNull(pages)) {
                if (page == null) continue
                for (i in page.indices) page[i] *= factor
            }
        }
    }

    fun reset(value: Double) {
        if (dense != null) {
            dense.fill(value)
        } else {
            defaultKey = value
            checkNotNull(pages).fill(null)
        }
    }
}
