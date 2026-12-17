package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray

private const val WATCH_PAGE_SHIFT = 10
private const val WATCH_PAGE_SIZE = 1 shl WATCH_PAGE_SHIFT
private const val WATCH_PAGE_MASK = WATCH_PAGE_SIZE - 1

internal class RootBoolWatchPostings(numBoolVars: Int, private val chargeGrowth: Boolean = false) {
    private class Page(size: Int) {
        val first = LongArray(size)
        var tails: Array<LongArrayList?>? = null
    }

    private val literalCount = numBoolVars.toLong() shl 1
    private val pages = arrayOfNulls<Page>(((literalCount + WATCH_PAGE_MASK) shr WATCH_PAGE_SHIFT).toInt())

    fun size(literal: Int): Int {
        val page = pages[literal shr WATCH_PAGE_SHIFT] ?: return 0
        val offset = literal and WATCH_PAGE_MASK
        if (page.first[offset] == 0L) return 0
        return 1 + (page.tails?.get(offset)?.size ?: 0)
    }

    fun factorAt(literal: Int, position: Int): Int = factorOf(entryAt(literal, position))

    fun blockerAt(literal: Int, position: Int): Int = entryAt(literal, position).toInt()

    private fun entryAt(literal: Int, position: Int): Long {
        val page = checkNotNull(pages[literal shr WATCH_PAGE_SHIFT])
        val offset = literal and WATCH_PAGE_MASK
        return if (position == 0) page.first[offset] else checkNotNull(page.tails?.get(offset))[position - 1]
    }

    fun append(literal: Int, factor: Int, blocker: Int): Long {
        val pageId = literal shr WATCH_PAGE_SHIFT
        var growth = 0L
        val slots = if (chargeGrowth) {
            minOf(WATCH_PAGE_SIZE.toLong(), literalCount - (pageId.toLong() shl WATCH_PAGE_SHIFT)).toInt()
        } else WATCH_PAGE_SIZE
        val page = pages[pageId] ?: Page(slots).also {
            pages[pageId] = it
            if (chargeGrowth) growth += slots + 1L
        }
        val offset = literal and WATCH_PAGE_MASK
        val packed = pack(factor, blocker)
        if (page.first[offset] == 0L) {
            page.first[offset] = packed
        } else {
            val tails = page.tails ?: arrayOfNulls<LongArrayList>(page.first.size).also {
                page.tails = it
                if (chargeGrowth) growth += it.size + 1L
            }
            val tail = tails[offset] ?: LongArrayList(initialCapacity = 1).also {
                tails[offset] = it
                if (chargeGrowth) growth += 2L
            }
            val previous = if (chargeGrowth) tail.borrowBackingArray().size else 0
            tail.add(packed)
            if (chargeGrowth && tail.size > previous) growth += previous + tail.borrowBackingArray().size.toLong()
        }
        return growth
    }

    fun set(literal: Int, position: Int, factor: Int, blocker: Int) {
        val page = checkNotNull(pages[literal shr WATCH_PAGE_SHIFT])
        val offset = literal and WATCH_PAGE_MASK
        val packed = pack(factor, blocker)
        if (position == 0) page.first[offset] = packed
        else checkNotNull(page.tails?.get(offset))[position - 1] = packed
    }

    fun truncateAndTrim(literal: Int, size: Int) {
        val page = pages[literal shr WATCH_PAGE_SHIFT] ?: return
        val offset = literal and WATCH_PAGE_MASK
        if (size == 0) page.first[offset] = 0L
        val tails = page.tails ?: return
        val tail = tails[offset] ?: return
        if (size <= 1) {
            tails[offset] = null
        } else {
            tail.truncateTo(size - 1)
            tail.trim()
        }
    }

    fun trimTail(literal: Int, fund: (work: Long, scratch: Long) -> Boolean): Boolean {
        val tail = tailAt(literal) ?: return false
        if (tail.borrowBackingArray().size <= tail.size) return false
        if (!fund(5L + tail.size * 2L, tail.size.toLong() * Long.SIZE_BYTES)) return false
        tail.trim()
        return true
    }

    fun prepareRemap(budget: ReclamationPreparation, literalCount: Int) {
        budget.atomic(2L * literalCount)
        for (page in pages) {
            budget.visit()
            if (page == null) continue
            budget.atomic(2L * page.first.size)
            for (tail in page.tails ?: continue) {
                budget.visit()
                if (tail != null) {
                    val capacity = tail.borrowBackingArray().size.toLong()
                    budget.atomic(3L * capacity, capacity * Long.SIZE_BYTES)
                }
            }
        }
    }

    fun observeMemory(sample: SharingMemoryObservation, protected: (Int) -> Boolean): Long {
        sample.ownedReferences(pages, pages.size.toLong(), true)
        var bytes = 0L
        for (page in pages) {
            sample.step()
            if (page == null) continue
            val pageBytes = page.first.size.toLong() * Long.SIZE_BYTES
            bytes += pageBytes
            sample.owned(page.first, pageBytes, true)
            val tails = page.tails
            if (tails != null) sample.ownedReferences(tails, tails.size.toLong(), true)
            for (offset in page.first.indices) {
                sample.step()
                val first = page.first[offset]
                if (first == 0L) continue
                var retained = protected(factorOf(first))
                val tail = tails?.get(offset) ?: continue
                for (i in 0 until tail.size) {
                    if (retained) break
                    retained = protected(factorOf(tail[i]))
                }
                val backing = tail.borrowBackingArray()
                val tailBytes = backing.size.toLong() * Long.SIZE_BYTES
                bytes += tailBytes
                sample.owned(backing, tailBytes, retained)
            }
        }
        return bytes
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

    // Bias the factor so zero always denotes an empty slot.
    private fun pack(factor: Int, blocker: Int): Long =
        ((factor + 1L) shl 32) or (blocker.toLong() and 0xFFFF_FFFFL)
}
