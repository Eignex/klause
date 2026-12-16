package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots only on populated pages. The public array view takes over if requested.
internal class NativeBoolAntecedents(private val size: Int) {
    private var pages = arrayOfNulls<Array<IntArray?>>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var dense: Array<IntArray?>? = null
    private var profileAnchor = -1
    private var profileWrites = 0L
    private var profileAbsentWrites = 0L
    private var profileAdds = 0L
    private var profileRemovals = 0L
    private var profileAllocations = 0L
    private var profileReleases = 0L
    private var profileAnchorChecks = 0L
    private var profileAnchorSlots = 0L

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
        val previous = pages[index]
        val page = previous ?: run {
            if (reason == null) {
                if (pages.size == 1) {
                    profileAbsentWrites++
                    profileWrite()
                }
                return
            }
            arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT))).also {
                pages[index] = it
            }
        }
        val offset = variable and PAGE_MASK
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) live[index]++
        if (old != null && reason == null && --live[index] == 0) {
            pages[index] = null
        }
        if (pages.size == 1) {
            if (previous == null) {
                profileAllocations++
                profileAnchor = offset
            }
            if (old == null && reason != null) profileAdds++
            if (old != null && reason == null) profileRemovals++
            if (pages[0] == null) profileReleases++
            if (reason == null && offset == profileAnchor) {
                profileAnchorChecks++
                profileAnchor = -1
                for (slot in page.indices) {
                    profileAnchorSlots++
                    if (page[slot] != null) {
                        profileAnchor = slot
                        break
                    }
                }
                check((profileAnchor < 0) == (live[0] == 0))
            }
            profileWrite()
        }
    }

    private fun profileWrite() {
        profileWrites++
        if (profileWrites <= 4L || (profileWrites and 65535L) == 0L) {
            println("c native-antecedent-occupancy session=${hashCode()} size=$size writes=$profileWrites " +
                "absent=$profileAbsentWrites adds=$profileAdds removals=$profileRemovals " +
                "allocations=$profileAllocations releases=$profileReleases anchorChecks=$profileAnchorChecks " +
                "anchorSlots=$profileAnchorSlots live=${live[0]}")
        }
    }

    fun materialize(): Array<IntArray?> {
        dense?.let { return it }
        val array = arrayOfNulls<IntArray>(size)
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        return array
    }

    fun forEach(visit: () -> Unit, action: (IntArray?) -> Unit) {
        val array = dense
        if (array != null) {
            array.forEach(action)
            return
        }
        for (page in pages) {
            visit()
            page?.forEach(action)
        }
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(live, live.size.toLong() * Int.SIZE_BYTES, true)
        sample.ownedReferences(pages, pages.size.toLong(), true)
        dense?.let { sample.ownedReferences(it, it.size.toLong(), true) }
        for (page in pages) {
            sample.step()
            if (page != null) sample.ownedReferences(page, page.size.toLong(), true)
        }
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
