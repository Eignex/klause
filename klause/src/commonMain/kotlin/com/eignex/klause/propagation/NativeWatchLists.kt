package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.solver.search.watchPostingClause
import com.eignex.util.collections.PagedIntColumn

// Each literal borrows its original source range. Mutations use private replacement pages and flat overflow arrays.
internal class NativeWatchLists(private val seed: NativeWatchSeed) {
    constructor(factors: Array<out Factor>, literalCount: Int) : this(NativeWatchSeed(factors, literalCount))

    var literalCount: Int = seed.literalCount
        private set
    private val baseCount: Int get() = seed.baseCount
    private val sizes = PagedIntColumn(literalCount)
    private val replacementPageCount =
        ((seed.postingCount + NATIVE_REPLACEMENT_MASK) ushr NATIVE_REPLACEMENT_SHIFT).toInt()
    private val replacements = arrayOfNulls<LongArray>(replacementPageCount)

    private fun replacementPageSize(page: Int): Int = minOf(
        NATIVE_REPLACEMENT_SIZE.toLong(),
        seed.postingCount - (page.toLong() shl NATIVE_REPLACEMENT_SHIFT),
    ).toInt()

    private class ContiguousPage(size: Int) {
        val entries = arrayOfNulls<LongArray>(size)
        val states = ByteArray(size)
        var active = 0
    }

    private var holderCount = ((literalCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt()
    private var contiguous: Array<ContiguousPage?>? = null
    private var contiguousPageCount = 0
    private var contiguousBytes = 0L
    private var replacedTailBytes = 0L
    var promotedLists = 0L
        private set
    var restoredLists = 0L
        private set
    var materializationWork = 0L
        private set
    var trimmedLists = 0L
        private set

    // Direct per-literal overflow arrays eliminate multi-level page indirections during split scans.
    private var overflow: Array<LongArray?> = emptyArray()
    private val spareTails = arrayOfNulls<LongArray>(NATIVE_WATCH_SPARE_TAIL_LIMIT)
    private var spareTailCount = 0
    private var tailRetired = LongArray(holderCount)

    // Tracks live tail holders per 64-literal page so overflow setup work stays invariant to the flat layout.
    private var tailPageUsed = ByteArray(holderCount)

    // Bit 7 records first-block expansion past the initial slot count; low bits record the logical directory shift.
    private var logicalOverflowState = ByteArray(0)
    private var learnedPrefixPages: Array<IntArray?>? = null
    private var learnedPrefixUsed: ByteArray? = null

    private fun noteTailAdded(lit: Int): Long {
        val page = lit ushr TAIL_SHIFT
        val used = tailPageUsed[page].toInt()
        tailPageUsed[page] = (used + 1).toByte()
        if (literalCount <= TAIL_SIZE) return 1L
        if (used > 0) return 3L
        return minOf(TAIL_SIZE, literalCount - (page shl TAIL_SHIFT)) + 7L
    }

    private fun noteTailRemoved(lit: Int) {
        val page = lit ushr TAIL_SHIFT
        val used = tailPageUsed[page].toInt()
        if (used > 0) tailPageUsed[page] = (used - 1).toByte()
        if (logicalOverflowState.isNotEmpty()) logicalOverflowState[lit] = 0
    }

    fun growLiterals(newLiteralCount: Int) {
        if (newLiteralCount <= literalCount) return
        sizes.grow(newLiteralCount)
        val oldLiteralCount = literalCount
        val newHolderCount = ((newLiteralCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt()
        if (overflow.isNotEmpty() && newLiteralCount > overflow.size) {
            overflow = overflow.copyOf(maxOf(newLiteralCount, overflow.size * 2))
        }
        if (logicalOverflowState.isNotEmpty() && newLiteralCount > logicalOverflowState.size) {
            logicalOverflowState = logicalOverflowState.copyOf(maxOf(newLiteralCount, logicalOverflowState.size * 2))
        }
        if (newHolderCount > tailRetired.size) {
            val nextSize = maxOf(newHolderCount, tailRetired.size * 2)
            tailRetired = tailRetired.copyOf(nextSize)
            tailPageUsed = tailPageUsed.copyOf(nextSize)
        }
        growLearnedPrefix(oldLiteralCount, newLiteralCount, newHolderCount)
        growContiguous(oldLiteralCount, newLiteralCount, newHolderCount)
        holderCount = newHolderCount
        literalCount = newLiteralCount
    }

    private fun growLearnedPrefix(oldLiteralCount: Int, newLiteralCount: Int, newHolderCount: Int) {
        val pages = learnedPrefixPages ?: return
        if (oldLiteralCount > 0) {
            val oldLastPage = (oldLiteralCount - 1) ushr TAIL_SHIFT
            val lastPage = pages[oldLastPage]
            if (lastPage != null) {
                val targetLen = minOf(TAIL_SIZE, newLiteralCount - (oldLastPage shl TAIL_SHIFT))
                if (targetLen > lastPage.size) pages[oldLastPage] = lastPage.copyOf(targetLen)
            }
        }
        if (newHolderCount > pages.size) {
            val nextSize = maxOf(newHolderCount, pages.size * 2)
            learnedPrefixPages = pages.copyOf(nextSize)
            learnedPrefixUsed = checkNotNull(learnedPrefixUsed).copyOf(nextSize)
        }
    }

    private fun growContiguous(oldLiteralCount: Int, newLiteralCount: Int, newHolderCount: Int) {
        val directory = contiguous ?: return
        if (oldLiteralCount > 0) {
            val oldLastPage = (oldLiteralCount - 1) ushr TAIL_SHIFT
            val lastPage = directory[oldLastPage]
            if (lastPage != null) {
                val targetLen = minOf(TAIL_SIZE, newLiteralCount - (oldLastPage shl TAIL_SHIFT))
                if (targetLen > lastPage.entries.size) {
                    val grown = ContiguousPage(targetLen)
                    lastPage.entries.copyInto(grown.entries)
                    lastPage.states.copyInto(grown.states)
                    grown.active = lastPage.active
                    directory[oldLastPage] = grown
                    contiguousBytes += contiguousPageBytes(targetLen) - contiguousPageBytes(lastPage.entries.size)
                }
            }
        }
        if (newHolderCount > directory.size) {
            val nextSize = maxOf(newHolderCount, directory.size * 2)
            contiguous = directory.copyOf(nextSize)
            contiguousBytes += (nextSize - directory.size).toLong() * Long.SIZE_BYTES
        }
    }

    private fun promotedFlat(lit: Int): LongArray? =
        contiguous?.get(lit ushr TAIL_SHIFT)?.entries?.get(lit and TAIL_MASK)

    fun borrowContiguous(lit: Int, capacity: Int = capacity(lit)): LongArray? =
        promotedFlat(lit) ?: if (capacity == 0 && overflow.isNotEmpty()) overflow[lit] else null

    fun borrowOverflow(lit: Int): LongArray? = if (overflow.isNotEmpty()) overflow[lit] else null

    fun replacementPage(offset: Int): LongArray? = replacements[offset ushr NATIVE_REPLACEMENT_SHIFT]

    private fun credit(words: Int, tailBytes: Long): Long = minOf(words.toLong() * Long.SIZE_BYTES, tailBytes)

    private fun fitsCopy(newBytes: Long): Boolean =
        contiguousBytes + newBytes <= NATIVE_CONTIGUOUS_COPY_LIMIT - MAX_RESTORE_OVERLAP

    private fun fitsAdmission(newBytes: Long, released: Long): Boolean =
        fitsCopy(newBytes) && contiguousBytes - replacedTailBytes + newBytes - released <= NATIVE_CONTIGUOUS_BYTE_BUDGET

    private fun initialAt(lit: Int, offset: Int): Long {
        val page = replacements[offset ushr NATIVE_REPLACEMENT_SHIFT] ?: return seed.posting(lit, offset)
        val slot = offset and NATIVE_REPLACEMENT_MASK
        val entry = page[slot]
        if (entry != 0L) return entry and Long.MAX_VALUE
        // A private page can retain the decoded blocker without allocating storage on a read.
        val original = seed.posting(lit, offset)
        page[slot] = original or Long.MIN_VALUE
        return original
    }

    private fun setInitial(lit: Int, offset: Int, entry: Long) {
        val index = offset ushr NATIVE_REPLACEMENT_SHIFT
        val page = replacements[index] ?: run {
            if (seed.posting(lit, offset) == entry) return
            LongArray(replacementPageSize(index)).also { replacements[index] = it }
        }
        // Valid packed watches have a nonnegative blocker and leave the high bit free.
        page[offset and NATIVE_REPLACEMENT_MASK] = entry or Long.MIN_VALUE
    }

    private fun capacity(lit: Int): Int = if (lit < seed.literalCount) seed.capacity(lit) else 0

    fun sourceStart(lit: Int): Int = if (lit < seed.literalCount) seed.start(lit) else 0

    fun sourceCapacity(lit: Int, start: Int): Int = if (lit < seed.literalCount) seed.start(lit + 1) - start else 0

    private fun sizeAndFlags(lit: Int, capacity: Int): Int = sizes[lit] xor capacity

    private fun setSizeAndFlags(lit: Int, capacity: Int, value: Int) {
        sizes[lit] = value xor capacity
    }

    fun size(lit: Int): Int = sizeAndFlags(lit, capacity(lit)) and Int.MAX_VALUE

    // A negative size requires compaction before the scan can borrow the list.
    fun sizeForScan(lit: Int, capacity: Int = capacity(lit)): Int {
        val size = sizeAndFlags(lit, capacity)
        return if (size < 0 || holdsLearnedRetired(lit)) -1 else size
    }

    fun markRootSourceRetired(lit: Int) {
        val cap = capacity(lit)
        val size = sizeAndFlags(lit, cap)
        if (size != 0) setSizeAndFlags(lit, cap, size or Int.MIN_VALUE)
    }

    // A literal can hold a learned posting either in overflow or in a reserved source prefix slot.
    fun markLearnedRetired(lit: Int) {
        val cap = capacity(lit)
        if (size(lit) > cap || learnedPrefixSize(lit) > 0) {
            val page = lit ushr TAIL_SHIFT
            tailRetired[page] = tailRetired[page] or (1L shl (lit and TAIL_MASK))
        }
    }

    fun holdsLearnedRetired(lit: Int): Boolean =
        tailRetired[lit ushr TAIL_SHIFT] and (1L shl (lit and TAIL_MASK)) != 0L

    fun clearLearnedRetired(lit: Int) {
        val page = lit ushr TAIL_SHIFT
        tailRetired[page] = tailRetired[page] and (1L shl (lit and TAIL_MASK)).inv()
    }

    fun clearRetired(lit: Int) {
        val cap = capacity(lit)
        setSizeAndFlags(lit, cap, sizeAndFlags(lit, cap) and Int.MAX_VALUE)
        clearLearnedRetired(lit)
    }

    private fun shrink(lit: Int, size: Int, capacity: Int, previousSizeAndFlags: Int) {
        val flags = if (size == 0) 0 else previousSizeAndFlags and Int.MIN_VALUE
        setSizeAndFlags(lit, capacity, size or flags)
    }

    private fun learnedPrefixSize(lit: Int): Int =
        learnedPrefixPages?.get(lit ushr TAIL_SHIFT)?.get(lit and TAIL_MASK) ?: 0

    private fun adjustLearnedPrefix(lit: Int, delta: Int) {
        if (delta == 0) return
        val pageIndex = lit ushr TAIL_SHIFT
        val slot = lit and TAIL_MASK
        var pages = learnedPrefixPages
        var used = learnedPrefixUsed
        if (pages == null) {
            if (delta < 0) return
            pages = arrayOfNulls(holderCount)
            used = ByteArray(holderCount)
            learnedPrefixPages = pages
            learnedPrefixUsed = used
        }
        var page = pages[pageIndex]
        if (page == null) {
            if (delta < 0) return
            page = IntArray(minOf(TAIL_SIZE, literalCount - (pageIndex shl TAIL_SHIFT)))
            pages[pageIndex] = page
        }
        val old = page[slot]
        val next = old + delta
        page[slot] = next
        val counts = checkNotNull(used)
        if (old == 0 && next > 0) {
            counts[pageIndex] = (counts[pageIndex].toInt() + 1).toByte()
        } else if (old > 0 && next == 0) {
            val remaining = counts[pageIndex].toInt() - 1
            counts[pageIndex] = remaining.toByte()
            if (remaining == 0) pages[pageIndex] = null
        }
    }

    operator fun get(lit: Int, index: Int): Long {
        val flat = promotedFlat(lit)
        if (flat != null) return flat[index]
        val capacity = capacity(lit)
        return if (index < capacity) initialAt(lit, seed.start(lit) + index)
        else overflowAt(lit, index - capacity)
    }

    private fun overflowAt(lit: Int, index: Int): Long = overflow[lit]!![index]

    fun prefixWriteWork(lit: Int, index: Int): Long {
        val cap = capacity(lit)
        if (index >= cap) return 0L
        val tracksLearned = size(lit) > cap || learnedPrefixSize(lit) > 0
        return (if (tracksLearned) 4L else 0L) +
            if (prefixWriteScratchBytes(lit, index) == 0L) 0L else 1L
    }

    fun prefixWriteScratchBytes(lit: Int, index: Int): Long {
        if (index >= capacity(lit)) return 0L
        val page = (seed.start(lit) + index) ushr NATIVE_REPLACEMENT_SHIFT
        return if (replacements[page] == null) replacementPageSize(page).toLong() * Long.SIZE_BYTES else 0L
    }

    operator fun set(lit: Int, index: Int, entry: Long) {
        val cap = capacity(lit)
        val flat = promotedFlat(lit)
        if (index < cap) {
            val old = if (flat != null) flat[index] else initialAt(lit, seed.start(lit) + index)
            val delta = (if (isLearned(entry)) 1 else 0) - (if (isLearned(old)) 1 else 0)
            if (delta != 0) {
                val trackTail = size(lit) <= cap
                val hadLearned = if (trackTail) learnedPrefixSize(lit) > 0 else false
                adjustLearnedPrefix(lit, delta)
                if (trackTail) {
                    val hasLearned = learnedPrefixSize(lit) > 0
                    if (!hadLearned && hasLearned) noteTailAdded(lit)
                    else if (hadLearned && !hasLearned) noteTailRemoved(lit)
                }
            }
        }
        writePosting(lit, index, entry, cap, flat)
    }

    // Replacing a blocker keeps the handle and its prefix count.
    fun refreshBlocker(lit: Int, index: Int, entry: Long): Long {
        val work = if (prefixWriteScratchBytes(lit, index) == 0L) 0L else 1L
        writePosting(lit, index, entry, capacity(lit), promotedFlat(lit))
        return work
    }

    private fun writePosting(lit: Int, index: Int, entry: Long, capacity: Int, flat: LongArray?) {
        if (flat != null) {
            flat[index] = entry
            return
        }
        if (index < capacity) setInitial(lit, seed.start(lit) + index, entry)
        else overflow[lit]!![index - capacity] = entry
    }

    private fun isLearned(entry: Long): Boolean = watchPostingClause(entry) >= baseCount

    fun append(lit: Int, entry: Long, availableWork: Long = -1L): Long {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val index = previousSizeAndFlags and Int.MAX_VALUE
        var work = 0L
        var flat = promotedFlat(lit)
        if (flat != null && index == flat.size) {
            work = prepareFlatAppend(lit, flat, index, capacity)
            materializationWork += work
            flat = promotedFlat(lit)
        }
        val hadTail = index > capacity || learnedPrefixSize(lit) > 0
        var overflowEntries: LongArray? = null
        if (index < capacity) {
            if (flat == null) {
                if (prefixWriteScratchBytes(lit, index) != 0L) work++
                setInitial(lit, seed.start(lit) + index, entry)
            } else {
                flat[index] = entry
            }
            if (isLearned(entry)) {
                if (!hadTail) work += noteTailAdded(lit)
                adjustLearnedPrefix(lit, 1)
                work += 2L
            }
            work++
        } else if (flat != null) {
            val overflowIndex = index - capacity
            if (!hadTail) work += noteTailAdded(lit)
            updatePromotedTailCredit(flat.size, overflowIndex, overflowIndex + 1)
            flat[index] = entry
            work += logicalOverflowAppendWork(lit, overflowIndex, capacity)
        } else {
            val overflowIndex = index - capacity
            val entries = ensureOverflowSlot(lit, overflowIndex)
            if (!hadTail) work += noteTailAdded(lit)
            work += logicalOverflowAppendWork(lit, overflowIndex, capacity)
            entries[overflowIndex] = entry
            overflowEntries = entries
        }
        setSizeAndFlags(lit, capacity, previousSizeAndFlags + 1)
        // Charge the bounded copy on append, outside funded reclamation.
        if (sizes.hasTwoAllocatedPages) work += sizes.materialize().size * 3L + 4L
        if (flat == null && capacity > 0 && overflowEntries != null) {
            val promoted = promoteIfMutated(lit, index + 1, capacity, overflowEntries, availableWork - work)
            materializationWork += promoted
            work += promoted
        }
        return work
    }

    private fun paidPrefix(lit: Int, capacity: Int): Boolean {
        if (capacity == 0) return true
        val start = seed.start(lit)
        val first = start ushr NATIVE_REPLACEMENT_SHIFT
        val last = (start + capacity - 1) ushr NATIVE_REPLACEMENT_SHIFT
        for (page in first..last) if (replacements[page] == null) return false
        return true
    }

    private fun promoteIfMutated(
        lit: Int,
        size: Int,
        capacity: Int,
        overflowEntries: LongArray,
        availableWork: Long,
    ): Long {
        val overflowSize = size - capacity
        if (availableWork < 0L || size > NATIVE_POSTING_SIZE ||
            overflowSize < NATIVE_MIN_TAIL_POSTINGS
        ) return 0L
        val pageIndex = lit ushr TAIL_SHIFT
        val slot = lit and TAIL_MASK
        var page = contiguous?.get(pageIndex)
        if (page?.states?.get(slot) == RESTORED_LIST || !paidPrefix(lit, capacity)) return 0L
        val newCapacity = promoteFlatCapacity(size)
        val entryBytes = newCapacity.toLong() * Long.SIZE_BYTES
        val tailCredit = credit(newCapacity, overflowCapacity(overflowSize).toLong() * Long.SIZE_BYTES)
        val entriesWork = newCapacity * 2L + size + 4L
        var work = 0L
        if (page == null) {
            val count = minOf(TAIL_SIZE, literalCount - (pageIndex shl TAIL_SHIFT))
            val newDirectory = contiguous == null
            val directoryBytes = if (newDirectory) holderCount.toLong() * Long.SIZE_BYTES else 0L
            val pageBytes = contiguousPageBytes(count)
            work = (if (newDirectory) holderCount * 2L + 4L else 0L) + count * 4L + 8L
            val trackerBytes = directoryBytes + pageBytes
            if (!fitsAdmission(trackerBytes + entryBytes, tailCredit) ||
                work + entriesWork > availableWork
            ) return 0L
            val directory = contiguous ?: arrayOfNulls<ContiguousPage>(holderCount)
            page = ContiguousPage(count)
            directory[pageIndex] = page
            contiguous = directory
            contiguousPageCount++
            contiguousBytes += trackerBytes
        } else if (!fitsAdmission(entryBytes, tailCredit) || entriesWork > availableWork) return 0L
        val entries = LongArray(newCapacity)
        val start = seed.start(lit)
        for (i in 0 until capacity) entries[i] = initialAt(lit, start + i)
        overflowEntries.copyInto(entries, destinationOffset = capacity, startIndex = 0, endIndex = overflowSize)
        overflow[lit] = null
        page.states[slot] = PROMOTED_LIST
        page.active++
        page.entries[slot] = entries
        contiguousBytes += entryBytes
        replacedTailBytes += tailCredit
        promotedLists++
        return work + entriesWork
    }

    private fun prepareFlatAppend(lit: Int, flat: LongArray, size: Int, capacity: Int): Long {
        val page = checkNotNull(contiguous?.get(lit ushr TAIL_SHIFT))
        val slot = lit and TAIL_MASK
        val grown = minOf(NATIVE_POSTING_SIZE, flat.size * 2)
        val newBytes = grown.toLong() * Long.SIZE_BYTES
        val oldBytes = flat.size.toLong() * Long.SIZE_BYTES
        val tailBytes = overflowCapacity(maxOf(0, size - capacity)).toLong() * Long.SIZE_BYTES
        val creditIncrease = credit(grown, tailBytes) - credit(flat.size, tailBytes)
        if (grown <= size || !fitsAdmission(newBytes, oldBytes + creditIncrease)) {
            return restoreSplit(lit, flat, size, capacity, page, slot)
        }
        page.entries[slot] = flat.copyOf(grown)
        contiguousBytes += newBytes - oldBytes
        replacedTailBytes += creditIncrease
        return grown * 2L + flat.size + 4L
    }

    fun trimAfterFalseSweep(lit: Int, availableWork: Long): Long {
        val page = contiguous?.get(lit ushr TAIL_SHIFT)
        val slot = lit and TAIL_MASK
        val flat = page?.entries?.get(slot)
        if (flat != null) return trimPromoted(lit, flat, page, slot, availableWork)
        if (capacity(lit) != 0 || overflow.isEmpty()) return 0L
        val entries = overflow[lit] ?: return 0L
        val size = size(lit)
        // Zero-capacity overflow arrays sit outside the contiguous byte budget, so trim only after large spikes.
        if (entries.size <= NATIVE_POSTING_SIZE ||
            size * NATIVE_CONTIGUOUS_TRIM_DIVISOR > entries.size
        ) return 0L
        val trimmed = maxOf(NATIVE_CONTIGUOUS_MIN_CAPACITY, overflowCapacity(size * 2))
        if (trimmed >= entries.size) return 0L
        val work = trimmed * 2L + size + 4L
        if (work > availableWork) return 0L
        val trimmedEntries = LongArray(trimmed)
        entries.copyInto(trimmedEntries, endIndex = size)
        overflow[lit] = trimmedEntries
        trimmedLists++
        materializationWork += work
        return work
    }

    private fun recycleTail(entries: LongArray) {
        val count = spareTailCount
        if (entries.size == NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE && count < spareTails.size) {
            spareTails[count] = entries
            spareTailCount = count + 1
        }
    }

    private fun releaseOverflow(lit: Int) {
        val entries = overflow[lit]
        overflow[lit] = null
        if (entries != null) recycleTail(entries)
    }

    private fun initOverflowTable(): Array<LongArray?> =
        arrayOfNulls<LongArray>(literalCount).also { overflow = it }

    private fun ensureOverflowSlot(lit: Int, overflowIndex: Int): LongArray {
        val table = if (overflow.isNotEmpty()) overflow else initOverflowTable()
        val current = table[lit]
        return when {
            current == null -> openOverflow(table, lit)
            overflowIndex < current.size -> current
            else -> growOverflow(table, lit, current)
        }
    }

    private fun openOverflow(table: Array<LongArray?>, lit: Int): LongArray {
        val count = spareTailCount
        val entries = if (count > 0) {
            val next = count - 1
            spareTailCount = next
            val reused = spareTails[next]
            spareTails[next] = null
            reused ?: LongArray(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE)
        } else {
            LongArray(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE)
        }
        table[lit] = entries
        return entries
    }

    private fun growOverflow(table: Array<LongArray?>, lit: Int, current: LongArray): LongArray {
        val grown = current.copyOf(current.size * 2)
        table[lit] = grown
        recycleTail(current)
        return grown
    }

    private fun updatePromotedTailCredit(flatWords: Int, oldOverflow: Int, newOverflow: Int) {
        val oldTail = overflowCapacity(oldOverflow).toLong() * Long.SIZE_BYTES
        val newTail = overflowCapacity(newOverflow).toLong() * Long.SIZE_BYTES
        if (oldTail != newTail) {
            replacedTailBytes += credit(flatWords, newTail) - credit(flatWords, oldTail)
        }
    }

    private fun trimPromoted(
        lit: Int,
        flat: LongArray,
        page: ContiguousPage,
        slot: Int,
        availableWork: Long,
    ): Long {
        val size = size(lit)
        // Quarter-capacity shrink by one halving step keeps O(1) amortized copy work across transient false sweeps.
        if (flat.size <= NATIVE_CONTIGUOUS_MIN_CAPACITY ||
            size * NATIVE_CONTIGUOUS_TRIM_DIVISOR > flat.size
        ) return 0L
        val trimmed = maxOf(NATIVE_CONTIGUOUS_MIN_CAPACITY, flat.size ushr 1)
        val released = flat.size - trimmed
        if (released <= 0) return 0L
        val work = trimmed * 2L + size + 4L
        if (work > availableWork || !fitsCopy(trimmed.toLong() * Long.SIZE_BYTES)) return 0L
        val entries = LongArray(trimmed)
        flat.copyInto(entries, endIndex = size)
        val tailBytes = overflowCapacity(maxOf(0, size - capacity(lit))).toLong() * Long.SIZE_BYTES
        page.entries[slot] = entries
        contiguousBytes -= released.toLong() * Long.SIZE_BYTES
        replacedTailBytes += credit(trimmed, tailBytes) - credit(flat.size, tailBytes)
        trimmedLists++
        materializationWork += work
        return work
    }

    private fun restoreSplit(
        lit: Int,
        flat: LongArray,
        size: Int,
        capacity: Int,
        page: ContiguousPage,
        slot: Int,
    ): Long {
        val prefix = minOf(size, capacity)
        if (prefix > 0) {
            val start = seed.start(lit)
            for (index in 0 until prefix) setInitial(lit, start + index, flat[index])
        }
        val overflowSize = maxOf(0, size - capacity)
        val credit = credit(flat.size, overflowCapacity(overflowSize).toLong() * Long.SIZE_BYTES)
        var restoreWork = prefix * 2L + 4L
        if (overflowSize > 0) {
            val table = if (overflow.isNotEmpty()) overflow else arrayOfNulls<LongArray>(literalCount).also {
                overflow = it
            }
            val restoredCap = overflowCapacity(overflowSize)
            val restored = LongArray(restoredCap)
            flat.copyInto(restored, destinationOffset = 0, startIndex = capacity, endIndex = size)
            table[lit] = restored
            restoreWork += restoredCap * 2L + overflowSize + 4L
        }
        // A live list that outgrew its allocation stays split until it empties.
        page.states[slot] = RESTORED_LIST
        restoredLists++
        releaseContiguous(page, slot)
        replacedTailBytes -= credit
        return restoreWork
    }

    private fun clearContiguous(lit: Int) {
        val directory = contiguous ?: return
        val pageIndex = lit ushr TAIL_SHIFT
        val page = directory[pageIndex] ?: return
        val slot = lit and TAIL_MASK
        if (page.states[slot] == 0.toByte()) return
        page.states[slot] = 0
        releaseContiguous(page, slot)
        if (--page.active == 0) {
            directory[pageIndex] = null
            contiguousBytes -= contiguousPageBytes(page.entries.size)
            if (--contiguousPageCount == 0) {
                contiguous = null
                contiguousBytes -= directory.size.toLong() * Long.SIZE_BYTES
            }
        }
    }

    private fun releaseContiguous(page: ContiguousPage, slot: Int) {
        val entries = page.entries[slot] ?: return
        contiguousBytes -= entries.size.toLong() * Long.SIZE_BYTES
        page.entries[slot] = null
    }

    // Logical overflow work follows fixed 16-entry blocks and 64-literal holder pages so search slice
    // pacing and core refinement budgets stay independent of the flat backing array layout.
    fun removalWork(lit: Int): Long = removalWork(lit, size(lit), capacity(lit))

    private fun removalWork(lit: Int, size: Int, capacity: Int): Long {
        val tailSize = maxOf(0, size - capacity)
        if (tailSize == 0 && learnedPrefixSize(lit) == 0) return 1L
        val directoryWork = if (literalCount > TAIL_SIZE && tailSize <= 1) 3L else 0L
        val tailRemoval = if (tailSize == 1 ||
            ((tailSize - 1 + (capacity and OVERFLOW_WORK_PAGE_MASK)) and OVERFLOW_WORK_PAGE_MASK) == 0
        ) 8L else 1L
        if (capacity == 0) return tailRemoval + directoryWork
        return directoryWork + if (tailSize > 0) tailRemoval + 2L else 4L
    }

    fun removalScratchBytes(lit: Int): Long =
        if (size(lit) - 1 == capacity(lit)) 0L else sizes.unallocatedPageBytes(lit)

    fun removeLast(lit: Int) {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val size = previousSizeAndFlags and Int.MAX_VALUE
        val nextSize = size - 1
        val flat = promotedFlat(lit)
        var removedLearned = false
        if (size > capacity) {
            if (flat != null) updatePromotedTailCredit(flat.size, size - capacity, nextSize - capacity)
            else if (nextSize == capacity) releaseOverflow(lit)
        } else {
            val removed = if (flat != null) flat[nextSize] else initialAt(lit, seed.start(lit) + nextSize)
            if (isLearned(removed)) {
                adjustLearnedPrefix(lit, -1)
                removedLearned = true
            }
        }
        if (nextSize <= capacity && learnedPrefixSize(lit) == 0) {
            if (size > capacity || removedLearned) noteTailRemoved(lit)
            clearLearnedRetired(lit)
        }
        shrink(lit, nextSize, capacity, previousSizeAndFlags)
        if (nextSize == 0) clearContiguous(lit)
    }

    // The scan starts after retirement compaction and can only shrink this literal's list.
    fun swapRemoveScanned(lit: Int, index: Int, size: Int, capacity: Int, flat: LongArray?): Long {
        val last = size - 1
        var work = removalWork(lit, size, capacity) + 4L
        var removedLearned = false
        if (index < capacity) {
            val start = seed.start(lit)
            val offset = start + index
            val repPage = replacements[offset ushr NATIVE_REPLACEMENT_SHIFT]
            work += (if (size > capacity || learnedPrefixSize(lit) > 0) 4L else 0L) +
                if (repPage == null) 1L else 0L
            val oldLearned = when {
                flat != null -> isLearned(flat[index])
                repPage != null -> {
                    val entry = repPage[offset and NATIVE_REPLACEMENT_MASK]
                    entry != 0L && isLearned(entry)
                }
                else -> false
            }
            if (index != last) {
                val moved = when {
                    flat != null -> flat[last]
                    last >= capacity -> overflow[lit]!![last - capacity]
                    else -> initialAt(lit, start + last)
                }
                when {
                    flat != null -> flat[index] = moved
                    repPage != null -> repPage[offset and NATIVE_REPLACEMENT_MASK] = moved or Long.MIN_VALUE
                    else -> setInitial(lit, offset, moved)
                }
                val delta = (if (last >= capacity && isLearned(moved)) 1 else 0) - (if (oldLearned) 1 else 0)
                if (delta != 0) {
                    adjustLearnedPrefix(lit, delta)
                    if (delta < 0) removedLearned = true
                }
            } else if (oldLearned) {
                adjustLearnedPrefix(lit, -1)
                removedLearned = true
            }
        } else if (flat != null) {
            flat[index] = flat[last]
        } else {
            val entries = overflow[lit]!!
            entries[index - capacity] = entries[last - capacity]
        }
        if (size > capacity) {
            if (flat != null && capacity > 0) updatePromotedTailCredit(flat.size, size - capacity, last - capacity)
            else if (last == capacity) releaseOverflow(lit)
        }
        if (last <= capacity && learnedPrefixSize(lit) == 0) {
            if (size > capacity || removedLearned) noteTailRemoved(lit)
            clearLearnedRetired(lit)
        }
        setSizeAndFlags(lit, capacity, last)
        if (last == 0) clearContiguous(lit)
        return work
    }

    fun truncationWork(lit: Int, count: Int): Long {
        val capacity = capacity(lit)
        val currentSize = size(lit)
        if (currentSize <= capacity && learnedPrefixSize(lit) == 0) return 1L
        val prefixRemoved = (minOf(currentSize, capacity) - count).coerceAtLeast(0)
        val pagesBefore = logicalTailPages(maxOf(0, currentSize - capacity), capacity)
        val pagesAfter = logicalTailPages(maxOf(0, count - capacity), capacity)
        val directoryWork = if (literalCount > TAIL_SIZE && count <= capacity) 3L else 0L
        return 1L + (pagesBefore - pagesAfter) * 8L + prefixRemoved * 2L + 2L + directoryWork
    }

    private fun logicalTailPages(tailSize: Int, capacity: Int): Int {
        if (tailSize <= 0) return 0
        return ((tailSize - 1 + (capacity and OVERFLOW_WORK_PAGE_MASK)) ushr OVERFLOW_WORK_PAGE_SHIFT) + 1
    }

    private fun logicalOverflowAppendWork(lit: Int, overflowIndex: Int, capacity: Int): Long {
        val pageOffset = capacity and OVERFLOW_WORK_PAGE_MASK
        val pos = overflowIndex + pageOffset
        val page = pos ushr OVERFLOW_WORK_PAGE_SHIFT
        val slot = if (page == 0) overflowIndex else pos and OVERFLOW_WORK_PAGE_MASK
        var work = 1L
        if (page > 0 && slot == 0) {
            val states = ensureLogicalOverflowState()
            val raw = states[lit].toInt()
            var dirShift = raw and LOGICAL_DIR_SHIFT_MASK
            val slots = 1 shl dirShift
            if (page >= slots) {
                work += slots * 3L + 1L
                while ((1 shl dirShift) <= page) dirShift++
                states[lit] = ((raw and LOGICAL_FIRST_PAGE_EXPANDED) or dirShift).toByte()
            }
            work += OVERFLOW_WORK_PAGE_SIZE * 2L + 4L
        } else if (page == 0) {
            val firstMax = OVERFLOW_WORK_PAGE_SIZE - pageOffset
            val initial = minOf(firstMax, NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE)
            if (slot == 0) {
                if (logicalOverflowState.isNotEmpty()) {
                    val raw = logicalOverflowState[lit].toInt()
                    if ((raw and LOGICAL_FIRST_PAGE_EXPANDED) != 0) {
                        logicalOverflowState[lit] = (raw and LOGICAL_DIR_SHIFT_MASK).toByte()
                    }
                }
                work += initial * 2L + 4L
            } else if (slot == initial && initial < firstMax) {
                val states = ensureLogicalOverflowState()
                val raw = states[lit].toInt()
                if ((raw and LOGICAL_FIRST_PAGE_EXPANDED) == 0) {
                    states[lit] = (raw or LOGICAL_FIRST_PAGE_EXPANDED).toByte()
                    work += firstMax * 2L + initial + 4L
                }
            }
        }
        return work
    }

    private fun ensureLogicalOverflowState(): ByteArray =
        if (logicalOverflowState.isNotEmpty()) logicalOverflowState
        else ByteArray(literalCount).also { logicalOverflowState = it }

    fun truncateTo(lit: Int, count: Int) {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val oldSize = previousSizeAndFlags and Int.MAX_VALUE
        val flat = promotedFlat(lit)
        val oldOverflow = maxOf(0, oldSize - capacity)
        val newOverflow = maxOf(0, count - capacity)
        val hadTail = oldOverflow > 0 || learnedPrefixSize(lit) > 0
        if (flat != null) {
            updatePromotedTailCredit(flat.size, oldOverflow, newOverflow)
        } else if (overflow.isNotEmpty()) {
            val arr = overflow[lit]
            if (arr != null) {
                if (newOverflow == 0) {
                    overflow[lit] = null
                } else if (arr.size > NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE &&
                    newOverflow * NATIVE_CONTIGUOUS_TRIM_DIVISOR <= arr.size
                ) {
                    val shrunk = LongArray(overflowCapacity(newOverflow))
                    arr.copyInto(shrunk, endIndex = newOverflow)
                    overflow[lit] = shrunk
                }
            }
        }
        releasePrefix(lit, flat, count, minOf(oldSize, capacity))
        if (newOverflow == 0 && learnedPrefixSize(lit) == 0) {
            if (hadTail) noteTailRemoved(lit)
            clearLearnedRetired(lit)
        }
        shrink(lit, count, capacity, previousSizeAndFlags)
        if (count == 0) clearContiguous(lit)
    }

    private fun releasePrefix(lit: Int, flat: LongArray?, start: Int, end: Int) {
        if (start >= end || learnedPrefixSize(lit) == 0) return
        val base = seed.start(lit)
        var removed = 0
        for (index in start until end) {
            if (isLearned(flat?.get(index) ?: initialAt(lit, base + index))) removed++
        }
        if (removed != 0) adjustLearnedPrefix(lit, -removed)
    }

    fun prepareReclamationStorage(budget: ReclamationPreparation) {
        val pagedSizes = !sizes.isDense
        var sizePageBytes = 0L
        val hasOverflow = overflow.isNotEmpty()
        for (lit in 0 until literalCount) {
            budget.visit()
            val ov = if (hasOverflow) overflow[lit] else null
            val flat = promotedFlat(lit)
            val tailBytes = when {
                ov != null -> ov.size.toLong() * Long.SIZE_BYTES
                flat != null -> overflowCapacity(maxOf(0, size(lit) - capacity(lit))).toLong() * Long.SIZE_BYTES
                else -> 0L
            }
            val bytes = capacity(lit).toLong() * Long.SIZE_BYTES + tailBytes
            val refs = if (ov != null || flat != null) 1L else 0L
            if (bytes != 0L) budget.atomic(bytes + refs, bytes + refs * Long.SIZE_BYTES)
            if (pagedSizes && sizePageBytes == 0L && learnedPrefixSize(lit) > 0 && size(lit) == capacity(lit)) {
                // Earlier truncations can return this page to defaults before the refilled slot shrinks.
                sizePageBytes = sizes.pageCapacityBytes(lit)
            }
            if (sizePageBytes != 0L && sizes.endsPage(lit)) {
                budget.atomic(sizePageBytes, sizePageBytes)
                sizePageBytes = 0L
            }
        }
    }

    private companion object {
        // One retirement bit per literal fits in a single word for the page.
        const val TAIL_SHIFT = 6
        const val TAIL_SIZE = 1 shl TAIL_SHIFT
        const val TAIL_MASK = TAIL_SIZE - 1

        // Fixed logical block width for overflow work charging across flat backing arrays.
        const val OVERFLOW_WORK_PAGE_SHIFT = 4
        const val OVERFLOW_WORK_PAGE_SIZE = 1 shl OVERFLOW_WORK_PAGE_SHIFT
        const val OVERFLOW_WORK_PAGE_MASK = OVERFLOW_WORK_PAGE_SIZE - 1
        const val LOGICAL_FIRST_PAGE_EXPANDED = 0x80
        const val LOGICAL_DIR_SHIFT_MASK = 0x3F
        const val PROMOTED_LIST: Byte = 1
        const val RESTORED_LIST: Byte = -1

        // Reserve one restored overflow array alongside the promoted copy during restoreSplit.
        const val MAX_RESTORE_OVERLAP = NATIVE_POSTING_SIZE.toLong() * Long.SIZE_BYTES

        fun overflowCapacity(overflowSize: Int): Int {
            if (overflowSize <= 0) return 0
            var cap = NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE
            while (cap < overflowSize) cap = cap shl 1
            return cap
        }

        fun promoteFlatCapacity(size: Int): Int = powerOfTwoCapacity(size + NATIVE_MIN_TAIL_POSTINGS)

        private fun powerOfTwoCapacity(required: Int): Int {
            if (required >= NATIVE_POSTING_SIZE) return NATIVE_POSTING_SIZE
            var cap = NATIVE_CONTIGUOUS_MIN_CAPACITY
            while (cap < required) cap = cap shl 1
            return cap
        }

        fun contiguousPageBytes(size: Int): Long =
            (size + 2L) * Long.SIZE_BYTES + size + Int.SIZE_BYTES
    }
}

// Replacement pages subdivide source handle pages (128 divides 1024), so one span never crosses either boundary.
internal const val NATIVE_REPLACEMENT_SHIFT: Int = 7
internal const val NATIVE_REPLACEMENT_SIZE: Int = 1 shl NATIVE_REPLACEMENT_SHIFT
internal const val NATIVE_REPLACEMENT_MASK: Int = NATIVE_REPLACEMENT_SIZE - 1
