package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots only on populated pages. The public array view takes over if requested.
internal class NativeBoolAntecedents(private val size: Int) {
    private var pages = arrayOfNulls<Array<IntArray?>>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var pageSlots = 0L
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
        val index = variable ushr PAGE_SHIFT
        val page = pages[index] ?: run {
            if (reason == null) return
            arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT))).also {
                pages[index] = it
                pageSlots += it.size
            }
        }
        val offset = variable and PAGE_MASK
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) live[index]++
        if (old != null && reason == null && --live[index] == 0) {
            pages[index] = null
            pageSlots -= page.size
        }
    }

    fun materialize(): Array<IntArray?> {
        dense?.let { return it }
        val array = arrayOfNulls<IntArray>(size)
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        pageSlots = 0L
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
        val referenceSlots = (dense?.size?.toLong() ?: pageSlots) + pages.size
        sample.ownedReferencesPool(this, referenceSlots, referenceSlots)
        sample.owned(live, live.size.toLong() * Int.SIZE_BYTES, true)
    }

    private companion object {
        const val PAGE_SHIFT = 8
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
