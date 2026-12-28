package com.eignex.klause.util

// An untouched page reads as zero. The final page covers only the declared range.
internal class PagedByteColumn private constructor(
    private var size: Int,
    private val promotion: ContiguousColumnPromotion?,
    initialDense: ByteArray?,
) {
    constructor(size: Int, promotion: ContiguousColumnPromotion? = null) : this(
        size,
        promotion?.takeIf { it.supports(size, Byte.SIZE_BYTES) },
        initialDense = null,
    )

    private var pageCount = if (initialDense != null) 0 else ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
    private var pages = if (initialDense != null) emptyArray() else arrayOfNulls<ByteArray>(pageCount)
    private var dense: ByteArray? = initialDense
    private var allocatedValues = if (initialDense != null) size.toLong() else 0L

    // A borrowed backing keeps its identity while propagation updates its entries.
    fun borrowContiguous(): ByteArray? = dense ?: if (pageCount == 1) pages[0] else null

    fun grow(newSize: Int) {
        if (newSize <= size) return
        val contiguous = dense
        if (contiguous != null) {
            if (newSize > contiguous.size) {
                dense = contiguous.copyOf(maxOf(newSize, contiguous.size * 2))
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
                    allocatedValues += targetLen - oldPage.size
                }
            }
        }
        val nextPageCount = ((newSize.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
        if (nextPageCount > pages.size) {
            pages = pages.copyOf(maxOf(nextPageCount, pages.size * 2))
        }
        pageCount = nextPageCount
        size = newSize
    }

    fun copyFullyAllocatedPages(maxSize: Int): ByteArray? {
        if (size > maxSize || pageCount <= 1 || allocatedValues != size.toLong()) return null
        val contiguous = ByteArray(size)
        for (page in 0 until pageCount) checkNotNull(pages[page]).copyInto(contiguous, page shl PAGE_SHIFT)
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
        val offset = index and PAGE_MASK
        val page = pages[pageIndex]
        if (page == null) {
            checkMissingIndex(index)
            if (value == 0.toByte()) return
            val installed = ByteArray(minOf(PAGE_SIZE, size - (pageIndex shl PAGE_SHIFT)))
            installed[offset] = value
            pages[pageIndex] = installed
            allocatedValues += installed.size
            if (allocatedValues == size.toLong() && promotion?.admit(pageCount, size) == true) {
                dense = if (pageCount == 1) installed else checkNotNull(copyFullyAllocatedPages(size))
                pages = emptyArray()
                pageCount = 0
            }
            return
        }
        page[offset] = value
    }

    private fun checkMissingIndex(index: Int) {
        if (index >= size) throw IndexOutOfBoundsException("Index $index out of bounds for length $size")
    }

    internal companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1

        fun dense(backing: ByteArray): PagedByteColumn = PagedByteColumn(backing.size, null, backing)
    }
}
