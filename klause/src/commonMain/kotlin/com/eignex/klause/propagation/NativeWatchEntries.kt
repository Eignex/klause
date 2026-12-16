package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

internal class NativeWatchEntries(initialSize: Int = 0) {
    private val pageOffset = initialSize and PAGE_MASK
    private var pages = arrayOfNulls<LongArray>(1)
    private var capacityWords = 0L
    var size = 0
        private set
    private var retirement = 0
    var retirementEpoch: Int
        get() = retirement and Int.MAX_VALUE
        set(value) {
            retirement = (retirement and Int.MIN_VALUE) or value
        }
    var holdsRetired: Boolean
        get() = retirement < 0
        set(value) {
            retirement = if (value) retirement or Int.MIN_VALUE else retirement and Int.MAX_VALUE
        }
    var learnedPrefixSize = 0
    val primitiveBytes: Long get() = 24L + capacityWords * Long.SIZE_BYTES
    val referenceSlots: Long get() = pages.size + 1L

    private fun pageIndex(position: Int): Int = (position + pageOffset) ushr PAGE_SHIFT

    private fun pageSlot(position: Int, page: Int): Int =
        if (page == 0) position else (position + pageOffset) and PAGE_MASK

    operator fun get(index: Int): Long {
        val page = pageIndex(index)
        return checkNotNull(pages[page])[pageSlot(index, page)]
    }

    operator fun set(index: Int, value: Long) {
        val page = pageIndex(index)
        checkNotNull(pages[page])[pageSlot(index, page)] = value
    }

    fun append(value: Long): Long {
        val index = pageIndex(size)
        val slot = pageSlot(size, index)
        var work = 1L
        if (index >= pages.size) {
            work += pages.size * 3L + 1L
            pages = pages.copyOf(maxOf(pages.size * 2, index + 1))
        }
        var page = pages[index]
        if (page == null) {
            work += 6L
            page = LongArray(1)
            pages[index] = page
            capacityWords++
        } else if (slot >= page.size) {
            val maxCapacity = if (index == 0) PAGE_SIZE - pageOffset else PAGE_SIZE
            val capacity = minOf(maxCapacity, page.size * 2)
            work += capacity * 2L + page.size + 4L
            capacityWords += capacity - page.size
            page = page.copyOf(capacity)
            pages[index] = page
        }
        page[slot] = value
        size++
        return work
    }

    val removalWork: Long get() = if (size == 1 || pageSlot(size - 1, pageIndex(size - 1)) == 0) 8L else 1L

    fun removeLast() {
        check(size > 0)
        size--
        val index = pageIndex(size)
        if (pageSlot(size, index) == 0) {
            val page = checkNotNull(pages[index])
            capacityWords -= page.size
            pages[index] = null
        }
    }

    fun truncationWork(count: Int): Long = 1L + (pages.size - pageSlots(count)) * 8L

    fun truncateTo(count: Int) {
        require(count in 0..size)
        for (index in pageSlots(count) until pages.size) {
            val page = pages[index] ?: continue
            capacityWords -= page.size
            pages[index] = null
        }
        size = count
    }

    fun sharingMemory(
        sample: SharingMemoryObservation,
        prefixProtected: Boolean = false,
        protected: (Long) -> Boolean,
    ): Boolean {
        var protectedWords = 0L
        for (index in pages.indices) {
            sample.step()
            val page = pages[index] ?: continue
            val start = if (index == 0) 0 else (index shl PAGE_SHIFT) - pageOffset
            val end = minOf(page.size, size - start)
            for (slot in 0 until end) {
                sample.step()
                if (protected(page[slot])) {
                    protectedWords += page.size
                    break
                }
            }
        }
        val retained = protectedWords > 0L || prefixProtected
        val protectedBytes = if (retained) 24L + protectedWords * Long.SIZE_BYTES else 0L
        sample.ownedPool(this, primitiveBytes, protectedBytes)
        sample.ownedReferences(this, 1L, retained)
        sample.ownedReferences(pages, pages.size.toLong(), retained)
        return retained
    }

    private fun pageSlots(count: Int): Int = if (count == 0) 0 else pageIndex(count - 1) + 1

    private companion object {
        const val PAGE_SHIFT = 4
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
