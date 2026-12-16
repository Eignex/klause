package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots only on populated pages. The public array view takes over if requested.
internal class NativeBoolAntecedents(private val size: Int) {
    private var pages = arrayOfNulls<Array<IntArray?>>(((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var live = IntArray(pages.size)
    private var dense: Array<IntArray?>? = null

    operator fun get(variable: Int): IntArray? {
        val array = dense
        return if (array != null) array[variable] else pages[variable ushr PAGE_SHIFT]?.get(variable and PAGE_MASK)
    }

    operator fun set(variable: Int, reason: IntArray?) {
        val array = dense
        if (array != null) {
            if (pages.isEmpty()) array[variable] = reason
            else replaceInPage(0, array, variable, reason)
            return
        }
        val index = variable ushr PAGE_SHIFT
        val page = pages[index] ?: run {
            if (reason == null) return
            arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT))).also {
                pages[index] = it
                // A sole page spans the entire column and can serve direct reads while it is live.
                if (pages.size == 1) dense = it
            }
        }
        replaceInPage(index, page, variable and PAGE_MASK, reason)
    }

    private fun replaceInPage(index: Int, page: Array<IntArray?>, offset: Int, reason: IntArray?) {
        val old = page[offset]
        page[offset] = reason
        if (old == null && reason != null) live[index]++
        if (old != null && reason == null && --live[index] == 0) {
            pages[index] = null
            if (pages.size == 1) dense = null
        }
    }

    fun materialize(): Array<IntArray?> {
        val current = dense
        if (current != null && pages.isEmpty()) return current
        val array = current ?: arrayOfNulls<IntArray>(size).also { copy ->
            for (index in pages.indices) pages[index]?.copyInto(copy, index shl PAGE_SHIFT)
        }
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        return array
    }

    fun forEach(visit: () -> Unit, action: (IntArray?) -> Unit) {
        val array = dense
        if (array != null && pages.isEmpty()) {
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
        if (pages.isEmpty()) dense?.let { sample.ownedReferences(it, it.size.toLong(), true) }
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
