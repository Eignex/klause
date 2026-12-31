package com.eignex.klause.solver.plan

// Component coordinates and ownership lists can span the whole source. Keep runs implicit and
// store other selections in primitive arrays, including when a descriptor exposes them as a List.
internal class ComponentIndices private constructor(
    override val size: Int,
    private val first: Int,
    private val values: IntArray? = null,
) : AbstractList<Int>(), RandomAccess {
    override fun get(index: Int): Int = valueAt(index)

    // The List bridge boxes each factor id on the JVM.
    inline fun forEachValue(visit: (Int) -> Unit) {
        for (index in 0 until size) visit(valueAt(index))
    }

    private fun valueAt(index: Int): Int {
        if (index < 0 || index >= size) throw IndexOutOfBoundsException("component index $index outside size $size")
        return values?.get(index) ?: first + index
    }

    companion object {
        fun range(size: Int): ComponentIndices = ComponentIndices(size, 0)

        fun snapshot(indices: List<Int>): ComponentIndices = when (indices) {
            is ComponentIndices -> indices
            else -> ComponentIndices(indices.size, 0, indices.toIntArray())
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
            if (count == last - first + 1) return ComponentIndices(count, first)
            val selected = IntArray(count)
            var position = 0
            for (index in first..last) {
                if (keep(index)) selected[position++] = index
            }
            return ComponentIndices(count, first, selected)
        }
    }
}
