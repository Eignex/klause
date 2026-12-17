package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

internal class NativeWatchEntries(initialSize: Int = 0, geometryOnly: Boolean = false) {
    private val pageOffset = initialSize and PAGE_MASK
    private var pages = if (geometryOnly) emptyArray() else arrayOfNulls<LongArray>(1)
    private var logicalPageSizes = if (geometryOnly) IntArray(1) else null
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
    val postingPayloadBytes: Long get() = capacityWords * Long.SIZE_BYTES
    val splitDirectoryGeometryBytes: Long get() = pages.size.toLong() * Int.SIZE_BYTES
    val allocatedGeometryBytes: Long get() = (logicalPageSizes?.size ?: 0).toLong() * Int.SIZE_BYTES
    val replacesPostingPayload: Boolean get() = logicalPageSizes != null
    val referenceSlots: Long get() = (logicalPageSizes?.size ?: pages.size) + 1L

    private fun pageIndex(position: Int): Int = (position + pageOffset) ushr PAGE_SHIFT

    private fun pageSlot(position: Int, page: Int): Int =
        if (page == 0) position else (position + pageOffset) and PAGE_MASK

    fun appendGeometryAllocationBytes(): Long {
        val geometry = logicalPageSizes ?: return 0L
        val index = pageIndex(size)
        if (index < geometry.size) return 0L
        return maxOf(geometry.size * 2, index + 1).toLong() * Int.SIZE_BYTES
    }

    operator fun get(index: Int): Long {
        val page = pageIndex(index)
        return checkNotNull(pages[page])[pageSlot(index, page)]
    }

    operator fun set(index: Int, value: Long) {
        val page = pageIndex(index)
        checkNotNull(pages[page])[pageSlot(index, page)] = value
    }

    val pageGeometryWork: Long get() = pages.size * 3L + 4L

    fun retainPageGeometry() {
        logicalPageSizes = IntArray(pages.size) { pages[it]?.size ?: 0 }
        pages = emptyArray()
    }

    fun restorePagePayload(entries: LongArray, sourceSize: Int): Long {
        val geometry = checkNotNull(logicalPageSizes)
        val restored = arrayOfNulls<LongArray>(geometry.size)
        var work = geometry.size * 2L + 4L
        for (index in geometry.indices) {
            val length = geometry[index]
            if (length == 0) continue
            val start = if (index == 0) 0 else (index shl PAGE_SHIFT) - pageOffset
            val count = minOf(length, size - start)
            val page = LongArray(length)
            entries.copyInto(page, 0, sourceSize + start, sourceSize + start + count)
            restored[index] = page
            work += length * 2L + count + 4L
        }
        pages = restored
        logicalPageSizes = null
        return work
    }

    fun append(value: Long): Long {
        val geometry = logicalPageSizes
        if (geometry != null) return appendLogical(geometry)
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
            val capacity = grownPageSize(index, page.size)
            work += capacity * 2L + page.size + 4L
            capacityWords += capacity - page.size
            page = page.copyOf(capacity)
            pages[index] = page
        }
        page[slot] = value
        size++
        return work
    }

    private fun appendLogical(geometry: IntArray): Long {
        val index = pageIndex(size)
        val slot = pageSlot(size, index)
        val lengths = if (index < geometry.size) geometry
        else geometry.copyOf(maxOf(geometry.size * 2, index + 1)).also { logicalPageSizes = it }
        val old = lengths[index]
        var work = if (lengths === geometry) 1L else geometry.size * 3L + 2L
        if (old == 0) {
            lengths[index] = 1
            capacityWords++
            work += 6L
        } else if (slot >= old) {
            val capacity = grownPageSize(index, old)
            lengths[index] = capacity
            capacityWords += capacity - old
            work += capacity * 2L + old + 4L
        }
        size++
        return work
    }

    private fun grownPageSize(index: Int, old: Int): Int =
        minOf(if (index == 0) PAGE_SIZE - pageOffset else PAGE_SIZE, old * 2)

    val removalWork: Long get() = if (size == 1 || pageSlot(size - 1, pageIndex(size - 1)) == 0) 8L else 1L

    fun removeLast() {
        check(size > 0)
        size--
        val index = pageIndex(size)
        if (pageSlot(size, index) == 0) {
            val geometry = logicalPageSizes
            if (geometry != null) {
                capacityWords -= geometry[index]
                geometry[index] = 0
                return
            }
            val page = checkNotNull(pages[index])
            capacityWords -= page.size
            pages[index] = null
        }
    }

    fun truncationWork(count: Int): Long = 1L + ((logicalPageSizes?.size ?: pages.size) - pageSlots(count)) * 8L

    fun truncateTo(count: Int) {
        require(count in 0..size)
        val geometry = logicalPageSizes
        if (geometry != null) {
            for (index in pageSlots(count) until geometry.size) {
                capacityWords -= geometry[index]
                geometry[index] = 0
            }
            size = count
            return
        }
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
        val geometry = logicalPageSizes
        if (geometry != null) {
            sample.ownedPool(this, 24L, if (prefixProtected) 24L else 0L)
            sample.owned(geometry, geometry.size.toLong() * Int.SIZE_BYTES, prefixProtected)
            sample.ownedReferences(this, 2L, prefixProtected)
            return prefixProtected
        }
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
        sample.ownedReferences(this, 2L, retained)
        sample.ownedReferences(pages, pages.size.toLong(), retained)
        return retained
    }

    val observedBytes: Long get() = logicalPageSizes?.let { 24L + it.size.toLong() * Int.SIZE_BYTES } ?: primitiveBytes

    private fun pageSlots(count: Int): Int = if (count == 0) 0 else pageIndex(count - 1) + 1

    private companion object {
        const val PAGE_SHIFT = 4
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
