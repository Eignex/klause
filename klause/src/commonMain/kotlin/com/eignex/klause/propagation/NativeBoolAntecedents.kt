package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots only on populated pages. The public array view takes over if requested.
internal class NativeBoolAntecedents(private val size: Int) {
    private var pages = arrayOfNulls<Array<IntArray?>>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var occupancy = IntArray(pages.size)
    private var dense: Array<IntArray?>? = null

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
        if (pages.size == 1) setSolePage(variable, reason) else setPaged(variable, reason)
    }

    private fun setSolePage(variable: Int, reason: IntArray?) {
        val page = pages[0] ?: run {
            if (reason == null) return
            val allocated = arrayOfNulls<IntArray>(size)
            allocated[variable] = reason
            occupancy[0] = variable
            pages[0] = allocated
            return
        }
        page[variable] = reason
        // A known live reason makes writes independent of the prior value until that reason is cleared.
        if (reason == null && variable == occupancy[0]) {
            val anchor = page.indexOfFirst { it != null }
            if (anchor < 0) pages[0] = null else occupancy[0] = anchor
        }
    }

    private fun setPaged(variable: Int, reason: IntArray?) {
        val index = variable ushr PAGE_SHIFT
        val page = pages[index] ?: run {
            if (reason == null) return
            arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT))).also {
                pages[index] = it
            }
        }
        val offset = variable and PAGE_MASK
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) occupancy[index]++
        if (old != null && reason == null && --occupancy[index] == 0) {
            pages[index] = null
        }
    }

    fun materialize(): Array<IntArray?> {
        dense?.let { return it }
        val array = arrayOfNulls<IntArray>(size)
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        dense = array
        pages = emptyArray()
        occupancy = IntArray(0)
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
        sample.owned(occupancy, occupancy.size.toLong() * Int.SIZE_BYTES, true)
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
