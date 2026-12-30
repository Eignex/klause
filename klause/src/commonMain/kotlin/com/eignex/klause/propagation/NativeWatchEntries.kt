package com.eignex.klause.propagation

internal class NativeWatchEntries(initialSize: Int = 0, geometryOnly: Boolean = false) {
    private val pageOffset = initialSize and PAGE_MASK

    // Keep the first page in the tail itself. A directory is needed only when a second page spills.
    private var firstPage: LongArray? = null
    private var laterPages = NO_PAGES
    private var logicalPageSizes = if (geometryOnly) IntArray(1) else null
    private val directorySize: Int get() = if (logicalPageSizes == null) laterPages.size + 1 else 0
    private var capacityWords = 0L
    var size = 0
        private set
    var learnedPrefixSize = 0
    val primitiveBytes: Long get() = 24L + capacityWords * Long.SIZE_BYTES
    val postingPayloadBytes: Long get() = capacityWords * Long.SIZE_BYTES
    val splitDirectoryGeometryBytes: Long get() = directorySize.toLong() * Int.SIZE_BYTES
    val allocatedGeometryBytes: Long get() = (logicalPageSizes?.size ?: 0).toLong() * Int.SIZE_BYTES
    val replacesPostingPayload: Boolean get() = logicalPageSizes != null
    val referenceSlots: Long get() = (logicalPageSizes?.size ?: directorySize) + 1L

    private fun pageIndex(position: Int): Int = (position + pageOffset) ushr PAGE_SHIFT

    private fun pageSlot(position: Int, page: Int): Int =
        if (page == 0) position else (position + pageOffset) and PAGE_MASK

    private fun pageAt(index: Int): LongArray? = if (index == 0) firstPage else laterPages[index - 1]

    private fun setPage(index: Int, page: LongArray?) {
        if (index == 0) firstPage = page else laterPages[index - 1] = page
    }

    fun appendGeometryAllocationBytes(): Long {
        val geometry = logicalPageSizes ?: return 0L
        val index = pageIndex(size)
        if (index < geometry.size) return 0L
        return maxOf(geometry.size * 2, index + 1).toLong() * Int.SIZE_BYTES
    }

    private inline fun <T> withPosting(index: Int, action: (LongArray, Int) -> T): T {
        val position = index + pageOffset
        val page = position ushr PAGE_SHIFT
        return if (page == 0) action(checkNotNull(firstPage), index)
        else action(checkNotNull(laterPages[page - 1]), position and PAGE_MASK)
    }

    operator fun get(index: Int): Long = withPosting(index) { page, slot -> page[slot] }

    operator fun set(index: Int, value: Long) {
        withPosting(index) { page, slot -> page[slot] = value }
    }

    val pageGeometryWork: Long get() = directorySize * 3L + 4L

    fun retainPageGeometry() {
        logicalPageSizes = IntArray(directorySize) { pageAt(it)?.size ?: 0 }
        firstPage = null
        laterPages = NO_PAGES
    }

    fun restorePagePayload(entries: LongArray, sourceSize: Int): Long {
        val geometry = checkNotNull(logicalPageSizes)
        val restored = if (geometry.size == 1) NO_PAGES else arrayOfNulls<LongArray>(geometry.size - 1)
        var first: LongArray? = null
        var work = geometry.size * 2L + 4L
        for (index in geometry.indices) {
            val length = geometry[index]
            if (length == 0) continue
            val start = if (index == 0) 0 else (index shl PAGE_SHIFT) - pageOffset
            val count = minOf(length, size - start)
            val page = LongArray(length)
            entries.copyInto(page, 0, sourceSize + start, sourceSize + start + count)
            if (index == 0) first = page else restored[index - 1] = page
            work += length * 2L + count + 4L
        }
        firstPage = first
        laterPages = restored
        logicalPageSizes = null
        return work
    }

    fun append(value: Long): Long {
        val geometry = logicalPageSizes
        if (geometry != null) return appendLogical(geometry)
        val index = pageIndex(size)
        val slot = pageSlot(size, index)
        var work = 1L
        val slots = directorySize
        if (index >= slots) {
            work += slots * 3L + 1L
            laterPages = laterPages.copyOf(maxOf(slots * 2, index + 1) - 1)
        }
        var page = pageAt(index)
        if (page == null) {
            val initial = initialPageSize(index)
            work += initial * 2L + 4L
            page = LongArray(initial)
            setPage(index, page)
            capacityWords += initial
        } else if (slot >= page.size) {
            val capacity = maxPageSize(index)
            work += capacity * 2L + page.size + 4L
            capacityWords += capacity - page.size
            page = page.copyOf(capacity)
            setPage(index, page)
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
            val initial = initialPageSize(index)
            lengths[index] = initial
            capacityWords += initial
            work += initial * 2L + 4L
        } else if (slot >= old) {
            val capacity = maxPageSize(index)
            lengths[index] = capacity
            capacityWords += capacity - old
            work += capacity * 2L + old + 4L
        }
        size++
        return work
    }

    private fun maxPageSize(index: Int): Int = if (index == 0) PAGE_SIZE - pageOffset else PAGE_SIZE

    private fun initialPageSize(index: Int): Int =
        if (index == 0) minOf(PAGE_SIZE - pageOffset, NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE) else PAGE_SIZE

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
            val page = checkNotNull(pageAt(index))
            capacityWords -= page.size
            setPage(index, null)
        }
    }

    fun truncationWork(count: Int): Long {
        require(count in 0..size)
        return 1L + (pageSlots(size) - pageSlots(count)) * 8L
    }

    fun truncateTo(count: Int) {
        require(count in 0..size)
        val livePages = pageSlots(size)
        val retainedPages = pageSlots(count)
        val geometry = logicalPageSizes
        if (geometry != null) {
            for (index in retainedPages until livePages) {
                capacityWords -= geometry[index]
                geometry[index] = 0
            }
            size = count
            return
        }
        for (index in retainedPages until livePages) {
            val page = checkNotNull(pageAt(index))
            capacityWords -= page.size
            setPage(index, null)
        }
        size = count
    }

    private fun pageSlots(count: Int): Int = if (count == 0) 0 else pageIndex(count - 1) + 1

    private companion object {
        val NO_PAGES = emptyArray<LongArray?>()
        const val PAGE_SHIFT = 4
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
