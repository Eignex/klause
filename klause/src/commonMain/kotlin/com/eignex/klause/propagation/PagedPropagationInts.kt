package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Untouched pages read as the column default. The last page fits the actual variable or literal range.
internal class PagedPropagationInts(private val size: Int, private val default: Int = 0) {
    private var pages = arrayOfNulls<IntArray>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var dense: IntArray? = null
    private var pageValues = 0L
    private val profile = if (pages.size == 1) Profile(size, default) else null

    val isDense: Boolean get() = dense != null
    val hasTwoAllocatedPages: Boolean get() = pages.size == 2 && pageValues == size.toLong()

    operator fun get(index: Int): Int {
        dense?.let { return it[index] }
        val page = pages[index ushr PAGE_SHIFT]
        profile?.read(page != null)
        return page?.get(index and PAGE_MASK) ?: default
    }

    operator fun set(index: Int, value: Int) {
        val array = dense
        if (array != null) {
            array[index] = value
            return
        }
        val pageIndex = index ushr PAGE_SHIFT
        val previous = pages[pageIndex]
        val page = previous ?: run {
            if (value == default) {
                profile?.write(value, value, false, false, true, 0)
                return
            }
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
        if (profile != null) profile.write(old, value, previous == null, pages[pageIndex] == null, false, live[pageIndex])
    }

    fun materialize(): IntArray {
        dense?.let { return it }
        profile?.materializing()
        val array = IntArray(size) { default }
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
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

    private class Profile(private val size: Int, private val default: Int) {
        private var reads = 0L
        private var absentReads = 0L
        private var writes = 0L
        private var absentWrites = 0L
        private var additions = 0L
        private var removals = 0L
        private var repeated = 0L
        private var allocations = 0L
        private var releases = 0L
        private var maxLive = 0
        private var caller = "unknown"

        fun read(resident: Boolean) {
            reads++
            if (!resident) absentReads++
        }

        fun write(old: Int, value: Int, allocated: Boolean, released: Boolean, absent: Boolean, live: Int) {
            writes++
            if (absent) absentWrites++
            if (old == default && value != default) additions++
            if (old != default && value == default) removals++
            if (old == value) repeated++
            if (allocated) allocations++
            if (released) releases++
            maxLive = maxOf(maxLive, live)
            if (writes == 1L) {
                caller = Throwable().stackTraceToString().lineSequence()
                    .firstOrNull { "PropagationState." in it }?.substringAfter("PropagationState.")?.trim()
                    ?: "other"
            }
            if (writes <= 3L || (writes and 32767L) == 0L) {
                println("c native-int-occupancy session=${hashCode()} size=$size default=$default caller=$caller " +
                    "reads=$reads absentReads=$absentReads writes=$writes absentWrites=$absentWrites adds=$additions " +
                    "removes=$removals repeated=$repeated allocations=$allocations releases=$releases " +
                    "live=$live maxLive=$maxLive")
            }
        }

        fun materializing() {
            println("c native-int-materialized session=${hashCode()} size=$size default=$default caller=$caller")
        }
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
