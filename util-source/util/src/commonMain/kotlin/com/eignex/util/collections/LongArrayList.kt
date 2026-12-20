package com.eignex.util.collections

import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.internals.grownListCapacity

/**
 * Primitive growable Long list backed by a doubling [LongArray]. [removeAtSwap] and
 * [removeValueSwap] swap-remove without preserving order. Not thread-safe.
 * A positive [initialCapacity] reserves storage immediately. Otherwise the first
 * nonempty append allocates at least eight slots.
 */
class LongArrayList(initialCapacity: Int = 0) : LongIndexedCollection {
    private var data: LongArray = if (initialCapacity > 0) LongArray(initialCapacity) else emptyLongArray()

    internal val primitiveCapacityBytesInternal: Long get() = data.size.toLong() * Long.SIZE_BYTES

    override var size: Int = 0
        private set

    /** Append [value], growing the backing array when needed. */
    fun add(value: Long) {
        val index = size
        if (index == data.size) grow()
        data[index] = value
        size = index + 1
    }

    /** Append all entries in [values] in their existing order. */
    fun addAll(values: LongArray) = addAll(values, 0, values.size)

    /** Append the live entries of [values] in order, including when appending this list to itself. */
    fun addAll(values: LongArrayList) = addAll(values.data, 0, values.size)

    /**
     * Append the half-open range `[fromIndex, toIndex)` from [values] in order.
     * @throws IndexOutOfBoundsException if an endpoint is outside the array.
     * @throws IllegalArgumentException if [fromIndex] exceeds [toIndex].
     */
    fun addAll(values: LongArray, fromIndex: Int, toIndex: Int) {
        if (fromIndex !in 0..values.size || toIndex !in 0..values.size) {
            throw IndexOutOfBoundsException("Range $fromIndex..<$toIndex, size ${values.size}")
        }
        require(fromIndex <= toIndex) { "Reversed range: $fromIndex..<$toIndex" }
        val newSize = size.toLong() + (toIndex - fromIndex)
        if (newSize > data.size) data = data.copyOf(grownListCapacity(data.size, newSize))
        values.copyInto(data, size, fromIndex, toIndex)
        size = newSize.toInt()
    }

    // Keep allocation and error-message construction out of the small JVM hot methods.
    private fun grow() {
        data = data.copyOf(grownListCapacity(data.size, size + 1L))
    }

    private fun failIndex(index: Int): Unit = throw IndexOutOfBoundsException("Index $index, size $size")

    /**
     * Return the element at [index].
     * @throws IndexOutOfBoundsException when [index] is outside the live elements.
     */
    override operator fun get(index: Int): Long {
        if (index < 0 || index >= size) failIndex(index)
        return data[index]
    }

    /**
     * Replace the element at [index].
     * @throws IndexOutOfBoundsException when [index] is outside the live elements.
     */
    operator fun set(index: Int, value: Long) {
        if (index < 0 || index >= size) failIndex(index)
        data[index] = value
    }

    /**
     * Insert [value] at [index], shifting the tail right; [size] appends to the list.
     * @throws IndexOutOfBoundsException when [index] is outside `0..size`.
     */
    fun insertAt(index: Int, value: Long) {
        if (index < 0 || index > size) failIndex(index)
        add(0L)
        for (i in size - 1 downTo index + 1) data[i] = data[i - 1]
        data[index] = value
    }

    /**
     * Swap-remove the element at [index] (O(1); does not preserve order).
     * @throws IndexOutOfBoundsException when [index] is outside the live elements.
     */
    fun removeAtSwap(index: Int) {
        if (index < 0 || index >= size) failIndex(index)
        data[index] = data[--size]
    }

    /** Find the first occurrence of [value] and swap-remove it; returns true if found. */
    fun removeValueSwap(value: Long): Boolean {
        val d = data
        val n = size
        for (i in 0 until n) {
            if (d[i] == value) {
                d[i] = d[n - 1]
                size = n - 1
                return true
            }
        }
        return false
    }

    /** Remove all live elements while retaining the allocated storage. */
    fun clear() {
        size = 0
    }

    /** Reduce the backing capacity to the live length, keeping one slot if already allocated. */
    fun trim() {
        val capacity = size.coerceAtLeast(1)
        if (data.size > capacity) data = data.copyOf(capacity)
    }

    /**
     * Truncate to [newSize], dropping the suffix. No-op if [newSize] is `>= size`.
     * @throws IllegalArgumentException when [newSize] is negative.
     */
    fun truncateTo(newSize: Int) {
        require(newSize >= 0) { "Size must be non-negative: $newSize" }
        if (newSize < size) size = newSize
    }

    /** Copy the live elements into a new array. */
    override fun toLongArray(): LongArray = data.copyOf(size)

    /** Snapshot the current contents as a boxed `Set<Long>`. */
    fun toSet(): Set<Long> {
        val s = HashSet<Long>(size)
        for (i in 0 until size) s.add(data[i])
        return s
    }

    /** Index of the first matching [value], or -1 when absent. */
    fun indexOf(value: Long): Int {
        for (i in 0 until size) if (data[i] == value) return i
        return -1
    }

    override fun contains(value: Long): Boolean = indexOf(value) >= 0

    override fun isEmpty(): Boolean = size == 0

    /** Return the last live element; requires a nonempty collection. */
    fun last(): Long = data[size - 1]

    /** Sort the live elements in place; [descending] reverses the result. */
    fun sort(descending: Boolean = false) {
        data.sort(0, size)
        if (descending) {
            var lo = 0
            var hi = size - 1
            while (lo < hi) {
                val t = data[lo]
                data[lo] = data[hi]
                data[hi] = t
                lo++
                hi--
            }
        }
    }

    /**
     * Index of the first element `>= element` in an ascending list, or [size] when none exists.
     */
    fun lowerBound(element: Long): Int {
        val idx = data.binarySearchLong(element, 0, size)
        return if (idx >= 0) idx else -(idx + 1)
    }

    override fun forEach(action: LongConsumer) {
        forEach { action.accept(it) }
    }

    /** Invoke [action] for each live element without boxing primitive storage. */
    inline fun forEach(action: (Long) -> Unit) {
        for (i in 0 until size) action(this[i])
    }

    internal val backingDataInternal: LongArray get() = data
}
