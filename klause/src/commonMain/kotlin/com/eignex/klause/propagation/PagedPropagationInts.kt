package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Untouched pages read as the column default. The last page fits the actual variable or literal range.
internal class PagedPropagationInts(private val size: Int, private val default: Int = 0) {
    private var pages = arrayOfNulls<IntArray>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var dense: IntArray? = null
    private var pageValues = 0L

    val isDense: Boolean get() = dense != null
    val hasTwoAllocatedPages: Boolean get() = pages.size == 2 && pageValues == size.toLong()

    fun borrowDense(): IntArray? = dense

    operator fun get(index: Int): Int =
        dense?.get(index) ?: pages[index ushr PAGE_SHIFT]?.get(index and PAGE_MASK) ?: default

    operator fun set(index: Int, value: Int) {
        val array = dense
        if (array != null) {
            array[index] = value
            return
        }
        val pageIndex = index ushr PAGE_SHIFT
        val page = pages[pageIndex] ?: run {
            if (value == default) return
            IntArray(minOf(PAGE_SIZE, size - (pageIndex shl PAGE_SHIFT))) { default }.also {
                pages[pageIndex] = it
                pageValues += it.size
            }
        }
        val offset = index and PAGE_MASK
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
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        return installDense(array)
    }

    inline fun materializeDecodedPages(decode: (Int, Int) -> Int): IntArray {
        check(hasTwoAllocatedPages)
        val array = IntArray(size)
        for (pageIndex in pages.indices) {
            val page = checkNotNull(pages[pageIndex])
            val start = pageIndex shl PAGE_SHIFT
            for (slot in page.indices) {
                val index = start + slot
                array[index] = decode(index, page[slot])
            }
        }
        return installDense(array)
    }

    private fun installDense(array: IntArray): IntArray {
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        pageValues = 0L
        return array
    }

    fun forEachStoredPage(visit: () -> Unit, action: (Int, IntArray) -> Unit) {
        val array = dense
        if (array != null) {
            action(0, array)
            return
        }
        for (index in pages.indices) {
            visit()
            pages[index]?.let { action(index shl PAGE_SHIFT, it) }
        }
    }

    private val storedValues: Long get() = dense?.size?.toLong() ?: pageValues
    val scanWork: Long get() = storedValues + pages.size
    val primitiveBytes: Long get() = (storedValues + live.size) * Int.SIZE_BYTES

    fun endsPage(index: Int): Boolean = index == size - 1 || (dense == null && index and PAGE_MASK == PAGE_MASK)

    fun pageCapacityBytes(index: Int): Long =
        minOf(PAGE_SIZE, size - (index and PAGE_MASK.inv())).toLong() * Int.SIZE_BYTES

    fun unallocatedPageBytes(index: Int): Long =
        if (dense != null || pages[index ushr PAGE_SHIFT] != null) 0L else pageCapacityBytes(index)

    fun observePage(index: Int, sample: SharingMemoryObservation, protected: Boolean) {
        val array = dense
        if (array != null) {
            sample.owned(array, array.size.toLong() * Int.SIZE_BYTES, true)
            return
        }
        val page = pages[index ushr PAGE_SHIFT] ?: return
        sample.owned(page, page.size.toLong() * Int.SIZE_BYTES, protected)
    }

    fun observeDirectory(sample: SharingMemoryObservation) {
        sample.owned(live, live.size.toLong() * Int.SIZE_BYTES, true)
        sample.ownedReferences(pages, pages.size.toLong(), true)
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        observeDirectory(sample)
        forEachStoredPage(sample::step) { _, page ->
            sample.owned(page, page.size.toLong() * Int.SIZE_BYTES, true)
        }
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
