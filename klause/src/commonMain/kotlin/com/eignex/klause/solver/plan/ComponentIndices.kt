package com.eignex.klause.solver.plan

// Component coordinates and ownership lists can span the whole source. Keep runs implicit and
// store other selections in primitive arrays, including when a descriptor exposes them as a List.
internal class ComponentIndices private constructor(
    override val size: Int,
    internal val rangeStart: Int,
    internal val backingValues: IntArray? = null,
    private val sorted: Boolean = true,
) : AbstractList<Int>(), RandomAccess {
    override fun get(index: Int): Int = valueAt(index)

    val isContiguous: Boolean get() = backingValues == null

    val rangeEndExclusive: Int get() = rangeStart + size

    fun valueAt(index: Int): Int {
        if (index < 0 || index >= size) throw IndexOutOfBoundsException("component index $index outside size $size")
        return backingValues?.get(index) ?: rangeStart + index
    }

    // Traverses primitive indices directly so JVM callers avoid boxing through List.get.
    inline fun forEachValue(visit: (Int) -> Unit) {
        val backing = backingValues
        if (backing != null) {
            for (index in backing.indices) visit(backing[index])
        } else {
            val start = rangeStart
            for (offset in 0 until size) visit(start + offset)
        }
    }

    fun allInRange(count: Int): Boolean {
        val backing = backingValues
        return when {
            size == 0 -> true
            backing == null -> rangeStart >= 0 && count >= rangeStart && size <= count - rangeStart
            else -> allValuesInRange(backing, count)
        }
    }

    fun containsValue(value: Int): Boolean {
        if (size == 0) return false
        val backing = backingValues
        return when {
            backing == null -> value >= rangeStart && value - rangeStart < size
            sorted -> binaryContains(backing, value)
            else -> linearContains(backing, value)
        }
    }

    companion object {
        internal val EMPTY = ComponentIndices(0, 0)

        fun range(size: Int): ComponentIndices {
            require(size >= 0) { "component range size must be non-negative" }
            return if (size == 0) EMPTY else ComponentIndices(size, 0)
        }

        fun snapshot(indices: List<Int>): ComponentIndices = when {
            indices is ComponentIndices -> indices
            indices.isEmpty() -> EMPTY
            else -> snapshotArray(indices.toIntArray())
        }

        private fun snapshotArray(array: IntArray): ComponentIndices {
            val start = array[0]
            var contiguous = start >= 0 && array.size <= Int.MAX_VALUE - start
            var isSorted = true
            for (index in 1 until array.size) {
                val prev = array[index - 1]
                val curr = array[index]
                if (curr < prev) isSorted = false
                if (contiguous && curr != prev + 1) contiguous = false
            }
            return if (contiguous) {
                ComponentIndices(array.size, start)
            } else {
                ComponentIndices(array.size, 0, array, isSorted)
            }
        }

        private fun allValuesInRange(values: IntArray, count: Int): Boolean {
            for (index in values.indices) {
                val value = values[index]
                if (value < 0 || value >= count) return false
            }
            return true
        }

        private fun binaryContains(values: IntArray, target: Int): Boolean {
            var low = 0
            var high = values.size - 1
            while (low <= high) {
                val mid = (low + high) ushr 1
                val value = values[mid]
                when {
                    value < target -> low = mid + 1
                    value > target -> high = mid - 1
                    else -> return true
                }
            }
            return false
        }

        private fun linearContains(values: IntArray, target: Int): Boolean {
            for (index in values.indices) {
                if (values[index] == target) return true
            }
            return false
        }

        inline fun select(size: Int, keep: (Int) -> Boolean): ComponentIndices {
            var first = 0
            var last = -1
            var count = 0
            for (index in 0 until size) {
                if (!keep(index)) continue
                if (count == 0) first = index
                last = index
                count++
            }
            return when {
                count == 0 -> EMPTY
                count == last - first + 1 -> ComponentIndices(count, first)
                else -> {
                    val selected = IntArray(count)
                    var position = 0
                    for (index in first..last) {
                        if (keep(index)) selected[position++] = index
                    }
                    ComponentIndices(count, first, selected, sorted = true)
                }
            }
        }
    }
}
