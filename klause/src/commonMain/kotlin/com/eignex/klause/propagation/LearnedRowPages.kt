package com.eignex.klause.propagation

import com.eignex.klause.util.MutableIntObjectIndex

// A page of learned rows. The first page has no directory slot.
internal abstract class DirectoryPage<P : DirectoryPage<P>> {
    var slot: MutableIntObjectIndex.Slot<P>? = null
    var queued = false
    var nextEmpty: P? = null
    abstract val occupied: Boolean
}

// Pages that lost their last row, unlinked later within a bounded cleanup. A page refilled while it waits stays linked.
internal class EmptyPages<P : DirectoryPage<P>>(
    private val unlink: (P) -> Unit,
    private val directoryWork: (Int) -> Long = { 0L },
) {
    private var head: P? = null
    private var tail: P? = null

    fun add(page: P) {
        if (page.queued) return
        page.queued = true
        val last = tail
        if (last == null) head = page else last.nextEmpty = page
        tail = page
    }

    inline fun drain(charge: (Long) -> Unit, unlinked: () -> Unit = {}) {
        while (true) {
            val page = head ?: return
            val slot = page.slot
            charge(when {
                page.occupied -> 8L
                slot == null -> 12L
                else -> 24L + directoryWork(slot.key)
            })
            head = page.nextEmpty
            if (head == null) tail = null
            page.nextEmpty = null
            page.queued = false
            if (!page.occupied) unlink(page)
            unlinked()
        }
    }
}

internal fun pageCapacityFor(rows: Int): Int = 1 shl (Int.SIZE_BITS - (rows - 1).countLeadingZeroBits())
