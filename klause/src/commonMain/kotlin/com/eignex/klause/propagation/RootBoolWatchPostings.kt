package com.eignex.klause.propagation

import com.eignex.util.collections.LongArrayList

private const val WATCH_PAGE_SHIFT = 10
private const val WATCH_PAGE_SIZE = 1 shl WATCH_PAGE_SHIFT
private const val WATCH_PAGE_MASK = WATCH_PAGE_SIZE - 1

internal class RootBoolWatchPostings(numBoolVars: Int) {
    private class Page {
        val first = LongArray(WATCH_PAGE_SIZE)
        var tails: Array<LongArrayList?>? = null
    }

    private val pages = arrayOfNulls<Page>(
        (((numBoolVars.toLong() shl 1) + WATCH_PAGE_MASK) shr WATCH_PAGE_SHIFT).toInt(),
    )

    fun size(literal: Int): Int {
        val page = pages[literal shr WATCH_PAGE_SHIFT] ?: return 0
        val offset = literal and WATCH_PAGE_MASK
        if (page.first[offset] == 0L) return 0
        return 1 + (page.tails?.get(offset)?.size ?: 0)
    }

    fun factorAt(literal: Int, position: Int): Int {
        val page = checkNotNull(pages[literal shr WATCH_PAGE_SHIFT])
        val offset = literal and WATCH_PAGE_MASK
        return factorOf(if (position == 0) page.first[offset] else checkNotNull(page.tails?.get(offset))[position - 1])
    }

    fun append(literal: Int, factor: Int, blocker: Int) {
        val pageId = literal shr WATCH_PAGE_SHIFT
        val page = pages[pageId] ?: Page().also { pages[pageId] = it }
        val offset = literal and WATCH_PAGE_MASK
        // Bias the factor so zero always denotes an empty slot.
        val packed = ((factor + 1L) shl 32) or (blocker.toLong() and 0xFFFF_FFFFL)
        if (page.first[offset] == 0L) {
            page.first[offset] = packed
        } else {
            val tails = page.tails ?: arrayOfNulls<LongArrayList>(WATCH_PAGE_SIZE).also { page.tails = it }
            val tail = tails[offset] ?: LongArrayList(initialCapacity = 1).also { tails[offset] = it }
            tail.add(packed)
        }
    }

    fun removeAtSwap(literal: Int, position: Int) {
        val page = checkNotNull(pages[literal shr WATCH_PAGE_SHIFT])
        val offset = literal and WATCH_PAGE_MASK
        val tails = page.tails
        val tail = tails?.get(offset)
        if (tail == null) {
            page.first[offset] = 0L
        } else {
            if (position == 0) {
                page.first[offset] = tail[tail.size - 1]
                tail.truncateTo(tail.size - 1)
            } else {
                tail.removeAtSwap(position - 1)
            }
            if (tail.size == 0) tails[offset] = null
        }
    }

    inline fun forEach(literal: Int, charge: (Int) -> Unit, visit: (factor: Int, blocker: Int) -> Unit) {
        val first = firstAt(literal)
        if (first == 0L) return
        val tail = tailAt(literal)
        val tailSize = tail?.size ?: 0
        charge(1 + tailSize)
        visit(factorOf(first), first.toInt())
        if (tail != null) {
            for (i in 0 until tailSize) {
                val packed = tail[i]
                visit(factorOf(packed), packed.toInt())
            }
        }
    }

    private fun firstAt(literal: Int): Long =
        pages[literal shr WATCH_PAGE_SHIFT]?.first?.get(literal and WATCH_PAGE_MASK) ?: 0L

    private fun tailAt(literal: Int): LongArrayList? =
        pages[literal shr WATCH_PAGE_SHIFT]?.tails?.get(literal and WATCH_PAGE_MASK)

    private fun factorOf(packed: Long): Int = ((packed ushr 32) - 1L).toInt()
}
