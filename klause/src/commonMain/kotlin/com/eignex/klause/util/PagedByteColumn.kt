package com.eignex.klause.util

// An untouched page reads as zero. The final page covers only the declared range.
internal class PagedByteColumn private constructor(
    private val size: Int,
    private val promotion: ContiguousColumnPromotion?,
    initialDense: ByteArray?,
) {
    constructor(size: Int, promotion: ContiguousColumnPromotion? = null) : this(
        size,
        promotion?.takeIf { it.supports(size, Byte.SIZE_BYTES) },
        initialDense = null,
    )

    private var pages = if (initialDense != null) emptyArray()
    else arrayOfNulls<ByteArray>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var dense: ByteArray? = initialDense
    private var allocatedValues = if (initialDense != null) size.toLong() else 0L

    // A borrowed backing keeps its identity while propagation updates its entries.
    fun borrowContiguous(): ByteArray? = dense ?: if (pages.size == 1) pages[0] else null

    fun copyFullyAllocatedPages(maxSize: Int): ByteArray? {
        if (size > maxSize || pages.size <= 1 || allocatedValues != size.toLong()) return null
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
        val offset = index and PAGE_MASK
        val page = pages[pageIndex]
        if (page == null) {
            checkMissingIndex(index)
            if (value == 0.toByte()) return
            val installed = ByteArray(minOf(PAGE_SIZE, size - (pageIndex shl PAGE_SHIFT)))
            installed[offset] = value
            pages[pageIndex] = installed
            allocatedValues += installed.size
            if (allocatedValues == size.toLong() && promotion?.admit(pages.size, size) == true) {
                dense = if (pages.size == 1) installed else checkNotNull(copyFullyAllocatedPages(size))
                pages = emptyArray()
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
