package com.eignex.klause.util

// An untouched page reads as zero. The final page covers only the declared range.
internal class PagedByteColumn(private val size: Int) {
    private var pages = arrayOfNulls<ByteArray>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var dense: ByteArray? = null
    private var retainWhenPopulated = false
    var primitiveBytes: Long = 0L
        private set

    // An installed page keeps its identity when its entries change.
    fun borrowSinglePage(): ByteArray? = dense ?: pages.singleOrNull()

    fun retainPopulatedPages() {
        retainWhenPopulated = true
        if (size > 0 && primitiveBytes == size.toLong()) moveToContiguous()
    }

    private fun moveToContiguous() {
        dense = pages.singleOrNull() ?: checkNotNull(copyFullyAllocatedPages(size))
        pages = emptyArray()
    }

    fun copyFullyAllocatedPages(maxSize: Int): ByteArray? {
        if (size > maxSize || pages.size <= 1 || primitiveBytes != size.toLong()) return null
        val contiguous = ByteArray(size)
        for (page in pages.indices) checkNotNull(pages[page]).copyInto(contiguous, page shl PAGE_SHIFT)
        return contiguous
    }

    operator fun get(index: Int): Byte {
        val contiguous = dense
        if (contiguous != null) return contiguous[index]
        val page = pages[index ushr PAGE_SHIFT] ?: run {
            checkMissingIndex(index)
            return 0
        }
        return page[index and PAGE_MASK]
    }

    operator fun set(index: Int, value: Byte) {
        val contiguous = dense
        if (contiguous != null) {
            contiguous[index] = value
            return
        }
        val pageIndex = index ushr PAGE_SHIFT
        val page = pages[pageIndex] ?: run {
            checkMissingIndex(index)
            if (value == 0.toByte()) return
            ByteArray(minOf(PAGE_SIZE, size - (pageIndex shl PAGE_SHIFT))).also {
                pages[pageIndex] = it
                primitiveBytes += it.size
            }
        }
        page[index and PAGE_MASK] = value
        if (retainWhenPopulated && primitiveBytes == size.toLong()) moveToContiguous()
    }

    private fun checkMissingIndex(index: Int) {
        if (index >= size) throw IndexOutOfBoundsException("Index $index out of bounds for length $size")
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.ownedReferences(pages, pages.size.toLong(), true)
        dense?.let { sample.owned(it, it.size.toLong(), true) }
        for (page in pages) {
            sample.step()
            if (page != null) sample.owned(page, page.size.toLong(), true)
        }
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
