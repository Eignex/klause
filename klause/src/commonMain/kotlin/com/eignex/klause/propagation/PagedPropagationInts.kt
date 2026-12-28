package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion

// Untouched pages read as the column default. The last page fits the actual variable or literal range.
internal class PagedPropagationInts(
    private var size: Int,
    private val default: Int = 0,
    promotion: ContiguousColumnPromotion? = null,
) {
    private val promotion = promotion?.takeIf { it.supports(size, Int.SIZE_BYTES) }
    private var pageCount = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
    private var pages = arrayOfNulls<IntArray>(pageCount)
    private var live = IntArray(pageCount)
    private var dense: IntArray? = null
    private var pageValues = 0L

    val isDense: Boolean get() = dense != null
    val hasTwoAllocatedPages: Boolean get() = pageCount == 2 && pageValues == size.toLong()

    fun grow(newSize: Int) {
        if (newSize <= size) return
        val array = dense
        if (array != null) {
            if (newSize > array.size) {
                val nextCap = maxOf(newSize, array.size * 2)
                val grown = IntArray(nextCap) { default }
                array.copyInto(grown, endIndex = size)
                dense = grown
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
                    val expanded = IntArray(targetLen) { default }
                    oldPage.copyInto(expanded)
                    pages[oldLastPage] = expanded
                    pageValues += targetLen - oldPage.size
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

    operator fun get(index: Int): Int =
        dense?.get(index) ?: pages[index ushr PAGE_SHIFT]?.get(index and PAGE_MASK) ?: default

    operator fun set(index: Int, value: Int) {
        val array = dense
        if (array != null) {
            array[index] = value
            return
        }
        val pageIndex = index ushr PAGE_SHIFT
        val offset = index and PAGE_MASK
        val page = pages[pageIndex]
        if (page == null) {
            if (value == default) return
            val installed = IntArray(minOf(PAGE_SIZE, size - (pageIndex shl PAGE_SHIFT))) { default }
            installed[offset] = value
            pages[pageIndex] = installed
            live[pageIndex] = 1
            pageValues += installed.size
            if (pageValues == size.toLong() && promotion?.admit(pageCount, size) == true) {
                if (pageCount == 1) installDense(installed) else materialize()
            }
            return
        }
        val old = page[offset]
        page[offset] = value
        if (old == default && value != default) live[pageIndex]++
        if (old != default && value == default && --live[pageIndex] == 0) {
            pages[pageIndex] = null
            pageValues -= page.size
        }
    }

    fun materialize(): IntArray {
        dense?.let { return it }
        val array = IntArray(size) { default }
        for (index in 0 until pageCount) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        installDense(array)
        return array
    }

    private fun installDense(array: IntArray) {
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        pageCount = 0
        pageValues = 0L
    }

    fun forEachStoredPage(visit: () -> Unit, action: (Int, IntArray) -> Unit) {
        val array = dense
        if (array != null) {
            action(0, array)
            return
        }
        for (index in 0 until pageCount) {
            visit()
            pages[index]?.let { action(index shl PAGE_SHIFT, it) }
        }
    }

    private val storedValues: Long get() = if (dense != null) size.toLong() else pageValues
    val scanWork: Long get() = storedValues + pageCount

    fun endsPage(index: Int): Boolean = index == size - 1 || (dense == null && index and PAGE_MASK == PAGE_MASK)

    fun pageCapacityBytes(index: Int): Long =
        minOf(PAGE_SIZE, size - (index and PAGE_MASK.inv())).toLong() * Int.SIZE_BYTES

    fun unallocatedPageBytes(index: Int): Long =
        if (dense != null || pages[index ushr PAGE_SHIFT] != null) 0L else pageCapacityBytes(index)

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
