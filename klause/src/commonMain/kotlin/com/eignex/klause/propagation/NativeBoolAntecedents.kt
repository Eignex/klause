package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots only on populated pages. The public array view takes over if requested.
internal class NativeBoolAntecedents(private val size: Int) {
    private var pages = arrayOfNulls<Array<IntArray?>>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var dense: Array<IntArray?>? = null
    private var populatedPages = 0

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
                populatedPages++
            }
        }
        val offset = variable and PAGE_MASK
        if (populatedPages == pages.size) {
            page[offset] = reason
            materialize()
            return
        }
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) live[index]++
        if (old != null && reason == null && --live[index] == 0) {
            pages[index] = null
            populatedPages--
        }
    }

    fun materialize(): Array<IntArray?> {
        dense?.let { return it }
        val array = pages.singleOrNull() ?: arrayOfNulls<IntArray>(size).also { target ->
            for (index in pages.indices) pages[index]?.copyInto(target, index shl PAGE_SHIFT)
        }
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
