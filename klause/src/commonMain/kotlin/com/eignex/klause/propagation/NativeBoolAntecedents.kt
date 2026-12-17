package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion
import com.eignex.klause.util.SharingMemoryObservation

// Native pins keep antecedent slots on demand until bounded promotion or public materialization.
internal class NativeBoolAntecedents(private val size: Int, promotion: ContiguousColumnPromotion? = null) {
    private val promotion = promotion?.takeIf { it.supports(size, Long.SIZE_BYTES) }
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
        val offset = variable and PAGE_MASK
        val page = pages[index]
        if (page == null) {
            if (reason == null) return
            val installed = arrayOfNulls<IntArray>(minOf(PAGE_SIZE, size - (index shl PAGE_SHIFT)))
            installed[offset] = reason
            pages[index] = installed
            live[index] = 1
            if (++populatedPages == pages.size && promotion?.admit(pages.size, size) == true) {
                if (pages.size == 1) installDense(installed) else materialize()
            }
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
        val array = arrayOfNulls<IntArray>(size)
        for (index in pages.indices) pages[index]?.copyInto(array, index shl PAGE_SHIFT)
        installDense(array)
        return array
    }

    private fun installDense(array: Array<IntArray?>) {
        dense = array
        pages = emptyArray()
        live = IntArray(0)
        populatedPages = 0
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
