package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation

// Initial posting ranges share storage across literals. A moving or learned watch can reuse a vacated
// slot in a range. Growth beyond a range owns pages that can be released independently.
internal class NativeWatchLists(factors: Array<out Factor>, val literalCount: Int) {
    private val baseCount = factors.size
    private val starts = IntArray(literalCount + 1)
    private val sizes = IntArray(literalCount)
    private val initial: Array<LongArray>
    private class TailPage(size: Int) {
        val entries = arrayOfNulls<NativeWatchEntries>(size)
        var used = 0
    }

    private val smallTails = if (literalCount <= TAIL_SIZE) arrayOfNulls<NativeWatchEntries>(literalCount) else null
    private val tailPages: Array<TailPage?> = if (smallTails != null) emptyArray() else arrayOfNulls<TailPage>(
        ((literalCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt(),
    )
    val populatedLiterals: Int
    val initialPostings: Long get() = starts[literalCount].toUInt().toLong()

    init {
        for (factor in factors) {
            val row = (factor as Clause).literals
            if (row.size < 2) continue
            starts[row[0] + 1]++
            starts[row[1] + 1]++
        }
        var populated = 0
        for (lit in 0 until literalCount) {
            if (starts[lit + 1] != 0) populated++
            starts[lit + 1] += starts[lit]
        }
        populatedLiterals = populated
        val pages = ((initialPostings + POSTING_MASK) ushr POSTING_SHIFT).toInt()
        initial = Array(pages) { page ->
            val start = page.toLong() shl POSTING_SHIFT
            LongArray(minOf(POSTING_SIZE.toLong(), initialPostings - start).toInt())
        }
        for (handle in factors.indices) {
            val row = (factors[handle] as Clause).literals
            if (row.size < 2) continue
            seed(row[0], packNativeWatch(handle, row[1]))
            seed(row[1], packNativeWatch(handle, row[0]))
        }
    }

    private fun seed(lit: Int, entry: Long) {
        setInitial(starts[lit] + sizes[lit], entry)
        sizes[lit]++
    }

    // Unsigned offsets fit two postings per factor even when the total crosses Int.MAX_VALUE.
    private fun initialAt(offset: Int): Long = initial[offset ushr POSTING_SHIFT][offset and POSTING_MASK]

    private fun setInitial(offset: Int, entry: Long) {
        initial[offset ushr POSTING_SHIFT][offset and POSTING_MASK] = entry
    }

    private fun capacity(lit: Int): Int = starts[lit + 1] - starts[lit]

    fun size(lit: Int): Int = sizes[lit] and Int.MAX_VALUE

    fun holdsRetired(lit: Int): Boolean = sizes[lit] < 0

    fun markRetired(lit: Int) {
        if (size(lit) != 0) sizes[lit] = sizes[lit] or Int.MIN_VALUE
    }

    fun clearRetired(lit: Int) {
        sizes[lit] = size(lit)
    }

    private fun resize(lit: Int, size: Int) {
        sizes[lit] = if (size == 0) 0 else size or (sizes[lit] and Int.MIN_VALUE)
    }

    private fun tail(lit: Int): NativeWatchEntries? =
        if (smallTails != null) smallTails[lit]
        else tailPages[lit ushr TAIL_SHIFT]?.entries?.get(lit and TAIL_MASK)

    private fun installTail(lit: Int, tail: NativeWatchEntries): Long {
        if (smallTails != null) {
            smallTails[lit] = tail
            return 1L
        }
        val index = lit ushr TAIL_SHIFT
        val present = tailPages[index]
        val page = present ?: TailPage(minOf(TAIL_SIZE, literalCount - (index shl TAIL_SHIFT)))
        page.entries[lit and TAIL_MASK] = tail
        page.used++
        if (present != null) return 3L
        tailPages[index] = page
        return page.entries.size + 7L
    }

    private fun clearTail(lit: Int) {
        if (smallTails != null) {
            smallTails[lit] = null
            return
        }
        val index = lit ushr TAIL_SHIFT
        val page = checkNotNull(tailPages[index])
        page.entries[lit and TAIL_MASK] = null
        if (--page.used == 0) tailPages[index] = null
    }

    fun retirementEpoch(lit: Int): Int = tail(lit)?.retirementEpoch ?: 0

    // A list can hold learned rows only if appending one has installed its sidecar.
    fun setRetirementEpoch(lit: Int, epoch: Int) {
        tail(lit)?.retirementEpoch = epoch
    }

    operator fun get(lit: Int, index: Int): Long {
        val capacity = capacity(lit)
        return if (index < capacity) initialAt(starts[lit] + index) else checkNotNull(tail(lit))[index - capacity]
    }

    fun prefixWriteWork(lit: Int, index: Int): Long =
        if (index < capacity(lit) && tail(lit) != null) 4L else 0L

    operator fun set(lit: Int, index: Int, entry: Long) {
        val offset = starts[lit] + index
        if (index < capacity(lit)) {
            val tail = tail(lit)
            if (tail != null) {
                if (isLearned(initialAt(offset))) tail.learnedPrefixSize--
                if (isLearned(entry)) tail.learnedPrefixSize++
            }
        }
        writePosting(lit, index, entry)
    }

    // Replacing a blocker keeps the handle and its prefix count.
    fun refreshBlocker(lit: Int, index: Int, entry: Long) = writePosting(lit, index, entry)

    private fun writePosting(lit: Int, index: Int, entry: Long) {
        val capacity = capacity(lit)
        if (index < capacity) setInitial(starts[lit] + index, entry)
        else checkNotNull(tail(lit))[index - capacity] = entry
    }

    private fun isLearned(entry: Long): Boolean = entry.toInt() >= baseCount

    fun append(lit: Int, entry: Long): Long {
        val index = size(lit)
        val capacity = capacity(lit)
        var work = 0L
        var tail = tail(lit)
        if (tail == null && (index >= capacity || isLearned(entry))) {
            tail = NativeWatchEntries(capacity)
            work += installTail(lit, tail)
        }
        if (index < capacity) {
            setInitial(starts[lit] + index, entry)
            if (isLearned(entry)) {
                checkNotNull(tail).learnedPrefixSize++
                work += 2L
            }
            work++
        } else work += checkNotNull(tail).append(entry)
        resize(lit, index + 1)
        return work
    }

    fun removalWork(lit: Int): Long {
        val tail = tail(lit) ?: return 1L
        val capacity = capacity(lit)
        val directoryWork = if (smallTails == null && tail.size <= 1) 3L else 0L
        if (capacity == 0) return tail.removalWork + directoryWork
        return directoryWork + if (size(lit) > capacity) tail.removalWork + 2L else 4L
    }

    fun removeLast(lit: Int) {
        val size = size(lit)
        val capacity = capacity(lit)
        val tail = tail(lit)
        if (tail != null) {
            if (size > capacity) tail.removeLast()
            else releasePrefix(lit, tail, size - 1, size)
            if (size == 1 || capacity != 0) releaseEmptyTail(lit, tail)
        }
        resize(lit, size - 1)
    }

    fun truncationWork(lit: Int, count: Int): Long {
        val tail = tail(lit) ?: return 1L
        val capacity = capacity(lit)
        val prefixRemoved = (minOf(size(lit), capacity) - count).coerceAtLeast(0)
        val directoryWork = if (smallTails == null && count <= capacity) 3L else 0L
        return tail.truncationWork(maxOf(0, count - capacity)) + prefixRemoved * 2L + 2L + directoryWork
    }

    fun truncateTo(lit: Int, count: Int) {
        val tail = tail(lit)
        if (tail != null) {
            val capacity = capacity(lit)
            tail.truncateTo(maxOf(0, count - capacity))
            releasePrefix(lit, tail, count, minOf(size(lit), capacity))
            releaseEmptyTail(lit, tail)
        }
        resize(lit, count)
    }

    private fun releasePrefix(lit: Int, tail: NativeWatchEntries, start: Int, end: Int) {
        val base = starts[lit]
        for (index in start until end) if (isLearned(initialAt(base + index))) tail.learnedPrefixSize--
    }

    private fun releaseEmptyTail(lit: Int, tail: NativeWatchEntries) {
        if (tail.size == 0 && tail.learnedPrefixSize == 0) clearTail(lit)
    }

    fun prepareReclamationStorage(budget: ReclamationPreparation) {
        for (lit in 0 until literalCount) {
            budget.visit()
            val tail = tail(lit)
            val bytes = capacity(lit).toLong() * Long.SIZE_BYTES + (tail?.primitiveBytes ?: 0L)
            val refs = tail?.referenceSlots ?: 0L
            if (bytes != 0L) budget.atomic(bytes + refs, bytes + refs * Long.SIZE_BYTES)
        }
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: (Long) -> Boolean): Long {
        var bytes = (starts.size.toLong() + sizes.size) * Int.SIZE_BYTES + initialPostings * Long.SIZE_BYTES
        sample.ownedPool(this, bytes, bytes)
        sample.ownedReferences(initial, initial.size.toLong(), true)
        if (smallTails != null) sample.ownedReferences(smallTails, smallTails.size.toLong(), true)
        else sample.ownedReferences(tailPages, tailPages.size.toLong(), true)
        var postings = 0L
        var protectedPage = false
        for (lit in 0 until literalCount) {
            sample.step()
            postings += size(lit)
            val tail = tail(lit)
            if (tail != null) {
                val retained = tail.sharingMemory(sample, prefixProtected(lit, tail, sample, protected), protected)
                protectedPage = protectedPage || retained
                bytes += tail.primitiveBytes
            }
            if (smallTails == null && (lit and TAIL_MASK == TAIL_MASK || lit == literalCount - 1)) {
                val page = tailPages[lit ushr TAIL_SHIFT]
                if (page != null) {
                    sample.owned(page, Int.SIZE_BYTES.toLong(), protectedPage)
                    sample.ownedReferences(page, 1L, protectedPage)
                    sample.ownedReferences(page.entries, page.entries.size.toLong(), protectedPage)
                    bytes += Int.SIZE_BYTES
                }
                protectedPage = false
            }
        }
        sample.record(mapOf("sessionWatchEntries" to postings))
        return bytes
    }

    private fun prefixProtected(
        lit: Int,
        tail: NativeWatchEntries,
        sample: SharingMemoryObservation,
        protected: (Long) -> Boolean,
    ): Boolean {
        if (tail.learnedPrefixSize == 0) return false
        for (index in 0 until minOf(size(lit), capacity(lit))) {
            sample.step()
            val entry = initialAt(starts[lit] + index)
            if (isLearned(entry) && protected(entry)) return true
        }
        return false
    }

    private companion object {
        const val TAIL_SHIFT = 6
        const val TAIL_SIZE = 1 shl TAIL_SHIFT
        const val TAIL_MASK = TAIL_SIZE - 1
        const val POSTING_SHIFT = 15
        const val POSTING_SIZE = 1 shl POSTING_SHIFT
        const val POSTING_MASK = POSTING_SIZE - 1
    }
}

internal fun packNativeWatch(handle: Int, blocker: Int): Long =
    (blocker.toLong() shl 32) or (handle.toLong() and 0xFFFF_FFFFL)
