package com.eignex.klause.propagation

import com.eignex.util.collections.ContiguousColumnPromotion

// Native pins keep antecedent slots on demand until bounded promotion.
internal class NativeBoolAntecedents(private var size: Int, promotion: ContiguousColumnPromotion? = null) {
    private val promotion = promotion?.takeIf { it.supports(size, Long.SIZE_BYTES) }
    private var pageCount = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
    private var pages = arrayOfNulls<Array<IntArray?>>(pageCount)
    private var live = IntArray(pageCount)
    private var dense: Array<IntArray?>? = null
    private var populatedPages = 0

    fun grow(newSize: Int) {
        if (newSize <= size) return
        val array = dense
        if (array != null) {
            if (newSize > array.size) {
                dense = array.copyOf(maxOf(newSize, array.size * 2))
            }
            size = newSize
            return
        }
        if (size > 0) {
            val oldLastPage = (size - 1) ushr PAGE_SHIFT
            val oldPage = pages[oldLastPage]
            if (oldPage != null) {
                val targetLen = minOf(PAGE_SIZE, newSize - (oldLastPage shl PAGE_SHIFT))
                if (targetLen > oldPage.size) {
                    pages[oldLastPage] = oldPage.copyOf(targetLen)
                }
            }
        }
        val nextPageCount = ((newSize.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
        if (nextPageCount > pages.size) {
            val nextCap = maxOf(nextPageCount, pages.size * 2)
            pages = pages.copyOf(nextCap)
            live = live.copyOf(nextCap)
        }
        pageCount = nextPageCount
        size = newSize
    }

    operator fun get(variable: Int): IntArray? {
        val array = dense
        return if (array != null) array[variable] else pages[variable ushr PAGE_SHIFT]?.get(variable and PAGE_MASK)
    }

    operator fun set(variable: Int, reason: IntArray?) {
        val array = dense
        if (array != null) {
            array[variable] = reason
            return
        }
        val index = variable ushr PAGE_SHIFT
        val offset = variable and PAGE_MASK
        val page = pages[index]
        if (page == null) {
            if (reason == null) return
            val installed = arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT)))
            installed[offset] = reason
            pages[index] = installed
            live[index] = 1
            if (++populatedPages == pageCount && promotion?.admit(pageCount, size) == true) {
                if (pageCount == 1) installDense(installed) else materialize()
            }
            return
        }
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) live[index]++
        if (old != null && reason == null && --live[index] == 0) {
            pages[index] = null
            populatedPages--
        }
    }

    val scanWork: Long
        get() {
            val array = dense
            if (array != null) return array.size.toLong()
            var work = pageCount.toLong()
            for (index in 0 until pageCount) {
                val page = pages[index]
                if (page != null) work += page.size.toLong()
            }
            return work
        }

    fun forEachNonNull(visit: () -> Unit, action: (IntArray) -> Unit) {
        val array = dense
        if (array != null) {
            for (i in array.indices) {
                visit()
                val reason = array[i]
                if (reason != null) action(reason)
            }
            return
        }
        for (index in 0 until pageCount) {
            visit()
            val page = pages[index] ?: continue
            for (i in page.indices) {
                visit()
                val reason = page[i]
                if (reason != null) action(reason)
            }
        }
    }

    private fun materialize() {
        val array = arrayOfNulls<IntArray>(size)
        for (index in 0 until pageCount) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        installDense(array)
    }

    private fun installDense(array: Array<IntArray?>) {
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        pageCount = 0
        populatedPages = 0
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
