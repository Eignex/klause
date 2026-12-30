package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.PagedIntColumn

// Each literal borrows its original source range. Mutations use private replacement pages and overflow.
internal class NativeWatchLists(private val seed: NativeWatchSeed) {
    constructor(factors: Array<out Factor>, literalCount: Int) : this(NativeWatchSeed(factors, literalCount))

    var literalCount: Int = seed.literalCount
        private set
    private val baseCount: Int get() = seed.baseCount
    private val sizes = PagedIntColumn(literalCount)
    private val replacementPageCount = ((seed.postingCount + REPLACEMENT_MASK) ushr REPLACEMENT_SHIFT).toInt()
    private val replacements = arrayOfNulls<LongArray>(replacementPageCount)

    private fun replacementPageSize(page: Int): Int =
        minOf(REPLACEMENT_SIZE.toLong(), seed.postingCount - (page.toLong() shl REPLACEMENT_SHIFT)).toInt()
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

    fun growLiterals(newLiteralCount: Int) {
        if (newLiteralCount <= literalCount) return
        sizes.grow(newLiteralCount)
        val oldLiteralCount = literalCount
        val newHolderCount = ((newLiteralCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt()
        growTails(oldLiteralCount, newLiteralCount, newHolderCount)
        growContiguous(oldLiteralCount, newLiteralCount, newHolderCount)
        holderCount = newHolderCount
        literalCount = newLiteralCount
    }

    private fun growTails(oldLiteralCount: Int, newLiteralCount: Int, newHolderCount: Int) {
        val small = smallTails
        if (small != null) {
            small.entries = small.entries.copyOf(minOf(newLiteralCount, TAIL_SIZE))
            if (newLiteralCount > TAIL_SIZE) {
                tailPages = arrayOfNulls(maxOf(newHolderCount, 4))
                if (small.used > 0) tailPages[0] = small
                smallTails = null
            }
            return
        }
        if (oldLiteralCount > 0) expandTailLastPage(oldLiteralCount, newLiteralCount)
        if (newHolderCount > tailPages.size) {
            tailPages = tailPages.copyOf(maxOf(newHolderCount, tailPages.size * 2))
        }
    }

    private fun expandTailLastPage(oldLiteralCount: Int, newLiteralCount: Int) {
        val oldLastPage = (oldLiteralCount - 1) ushr TAIL_SHIFT
        val lastPage = tailPages[oldLastPage] ?: return
        val targetLen = minOf(TAIL_SIZE, newLiteralCount - (oldLastPage shl TAIL_SHIFT))
        if (targetLen <= lastPage.entries.size) return
        lastPage.entries = lastPage.entries.copyOf(targetLen)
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

    fun borrowContiguous(lit: Int): LongArray? =
        contiguous?.get(lit ushr TAIL_SHIFT)?.entries?.get(lit and TAIL_MASK)

    private fun credit(words: Int, tailBytes: Long): Long = minOf(words.toLong() * Long.SIZE_BYTES, tailBytes)

    private fun fitsCopy(newBytes: Long): Boolean =
        contiguousBytes + newBytes <= NATIVE_CONTIGUOUS_COPY_LIMIT - MAX_RESTORE_OVERLAP

    private fun fitsAdmission(newBytes: Long, released: Long): Boolean =
        fitsCopy(newBytes) && contiguousBytes - replacedTailBytes + newBytes - released <= NATIVE_CONTIGUOUS_BYTE_BUDGET

    private class TailPage(size: Int) {
        var entries = arrayOfNulls<NativeWatchEntries>(size)
        var used = 0
        var retired = 0L
    }

    private var smallTails = if (literalCount <= TAIL_SIZE) TailPage(literalCount) else null
    private var tailPages: Array<TailPage?> = if (smallTails != null) emptyArray() else arrayOfNulls<TailPage>(
        holderCount,
    )

    private fun initialAt(lit: Int, offset: Int): Long {
        val page = replacements[offset ushr REPLACEMENT_SHIFT] ?: return seed.posting(lit, offset)
        val slot = offset and REPLACEMENT_MASK
        val entry = page[slot]
        if (entry != 0L) return entry and Long.MAX_VALUE
        // A private page can retain the decoded blocker without allocating storage on a read.
        val original = seed.posting(lit, offset)
        page[slot] = original or Long.MIN_VALUE
        return original
    }

    private fun setInitial(lit: Int, offset: Int, entry: Long) {
        val index = offset ushr REPLACEMENT_SHIFT
        val page = replacements[index] ?: run {
            if (seed.posting(lit, offset) == entry) return
            LongArray(replacementPageSize(index)).also { replacements[index] = it }
        }
        // Valid packed watches have a nonnegative blocker and leave the high bit free.
        page[offset and REPLACEMENT_MASK] = entry or Long.MIN_VALUE
    }

    private fun capacity(lit: Int): Int = if (lit < seed.literalCount) seed.capacity(lit) else 0

    fun sourceStart(lit: Int): Int = if (lit < seed.literalCount) seed.start(lit) else 0

    fun sourceCapacity(lit: Int, start: Int): Int = if (lit < seed.literalCount) seed.start(lit + 1) - start else 0

    private fun sizeAndFlags(lit: Int, capacity: Int): Int = sizes[lit] xor capacity

    private fun setSizeAndFlags(lit: Int, value: Int) {
        sizes[lit] = value xor capacity(lit)
    }

    fun size(lit: Int): Int = sizeAndFlags(lit, capacity(lit)) and Int.MAX_VALUE

    // A negative size requires compaction before the scan can borrow the list.
    fun sizeForScan(lit: Int, capacity: Int = capacity(lit)): Int {
        val size = sizeAndFlags(lit, capacity)
        return if (size < 0 || holdsLearnedRetired(lit)) -1 else size
    }

    fun markRootSourceRetired(lit: Int) {
        if (size(lit) != 0) setSizeAndFlags(lit, sizeAndFlags(lit, capacity(lit)) or Int.MIN_VALUE)
    }

    // A learned posting has a sidecar even when it occupies a reserved source slot.
    fun markLearnedRetired(lit: Int) {
        val page = tailPage(lit) ?: return
        val slot = lit and TAIL_MASK
        if (page.entries[slot] != null) page.retired = page.retired or (1L shl slot)
    }

    fun holdsLearnedRetired(lit: Int): Boolean {
        val page = tailPage(lit) ?: return false
        return page.retired and (1L shl (lit and TAIL_MASK)) != 0L
    }

    fun clearLearnedRetired(lit: Int) {
        val page = tailPage(lit) ?: return
        page.retired = page.retired and (1L shl (lit and TAIL_MASK)).inv()
    }

    fun clearRetired(lit: Int) {
        setSizeAndFlags(lit, size(lit))
        clearLearnedRetired(lit)
    }

    private fun resize(
        lit: Int,
        size: Int,
        capacity: Int = capacity(lit),
        previousSizeAndFlags: Int = if (size == 0) 0 else sizeAndFlags(lit, capacity),
    ) {
        val flags = if (size == 0) 0 else previousSizeAndFlags and Int.MIN_VALUE
        sizes[lit] = (size or flags) xor capacity
    }

    private fun tailPage(lit: Int): TailPage? = smallTails ?: tailPages[lit ushr TAIL_SHIFT]

    private fun tail(lit: Int): NativeWatchEntries? = tailPage(lit)?.entries?.get(lit and TAIL_MASK)

    private fun installTail(lit: Int, tail: NativeWatchEntries): Long {
        val small = smallTails
        if (small != null) {
            small.entries[lit] = tail
            small.used++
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
        val page = checkNotNull(tailPage(lit))
        val slot = lit and TAIL_MASK
        page.entries[slot] = null
        page.retired = page.retired and (1L shl slot).inv()
        if (--page.used == 0 && smallTails == null) tailPages[lit ushr TAIL_SHIFT] = null
    }

    operator fun get(lit: Int, index: Int): Long {
        val flat = borrowContiguous(lit)
        if (flat != null) return flat[index]
        val capacity = capacity(lit)
        return if (index < capacity) initialAt(lit, seed.start(lit) + index)
        else checkNotNull(tail(lit))[index - capacity]
    }

    // Keep the scan reader small enough to inline without holding an overflow reference.
    fun scanSplitPosting(lit: Int, index: Int, sourceStart: Int, capacity: Int): Long =
        if (index < capacity) initialAt(lit, sourceStart + index) else overflowAt(lit, index - capacity)

    private fun overflowAt(lit: Int, index: Int): Long = checkNotNull(tail(lit))[index]

    fun prefixWriteWork(lit: Int, index: Int): Long {
        if (index >= capacity(lit)) return 0L
        return (if (tail(lit) == null) 0L else 4L) +
            if (prefixWriteScratchBytes(lit, index) == 0L) 0L else 1L
    }

    fun prefixWriteScratchBytes(lit: Int, index: Int): Long {
        if (index >= capacity(lit)) return 0L
        val page = (seed.start(lit) + index) ushr REPLACEMENT_SHIFT
        return if (replacements[page] == null) replacementPageSize(page).toLong() * Long.SIZE_BYTES else 0L
    }

    operator fun set(lit: Int, index: Int, entry: Long) {
        val cap = capacity(lit)
        if (index < cap) {
            val offset = seed.start(lit) + index
            val tail = tail(lit)
            if (tail != null) {
                if (isLearned(borrowContiguous(lit)?.get(index) ?: initialAt(lit, offset))) tail.learnedPrefixSize--
                if (isLearned(entry)) tail.learnedPrefixSize++
            }
        }
        writePosting(lit, index, entry)
    }

    // Replacing a blocker keeps the handle and its prefix count.
    fun refreshBlocker(lit: Int, index: Int, entry: Long): Long {
        val work = if (prefixWriteScratchBytes(lit, index) == 0L) 0L else 1L
        writePosting(lit, index, entry)
        return work
    }

    private fun writePosting(lit: Int, index: Int, entry: Long) {
        val flat = borrowContiguous(lit)
        if (flat != null) {
            flat[index] = entry
            return
        }
        val capacity = capacity(lit)
        if (index < capacity) setInitial(lit, seed.start(lit) + index, entry)
        else checkNotNull(tail(lit))[index - capacity] = entry
    }

    private fun isLearned(entry: Long): Boolean = (entry.toInt() and Int.MAX_VALUE) >= baseCount

    fun append(lit: Int, entry: Long, availableWork: Long = -1L): Long {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val index = previousSizeAndFlags and Int.MAX_VALUE
        var work = 0L
        var flat = borrowContiguous(lit)
        var tail = tail(lit)
        val needsTail = tail == null && (index >= capacity || isLearned(entry))
        if (flat != null) {
            val newGeometry = when {
                needsTail -> Int.SIZE_BYTES.toLong()
                index >= capacity -> tail?.appendGeometryAllocationBytes() ?: 0L
                else -> 0L
            }
            if (index == flat.size || newGeometry != 0L) {
                work = prepareFlatAppend(lit, flat, index, capacity, tail, newGeometry)
                materializationWork += work
                flat = borrowContiguous(lit)
            }
        }
        if (needsTail) {
            tail = NativeWatchEntries(capacity, geometryOnly = flat != null)
            if (flat != null) contiguousBytes += tail.allocatedGeometryBytes
            work += installTail(lit, tail)
        }
        if (index < capacity) {
            if (prefixWriteScratchBytes(lit, index) != 0L) work++
            if (flat == null) setInitial(lit, seed.start(lit) + index, entry)
            if (isLearned(entry)) {
                checkNotNull(tail).learnedPrefixSize++
                work += 2L
            }
            work++
        } else {
            val entries = checkNotNull(tail)
            val priorTail = if (flat != null) entries.postingPayloadBytes else 0L
            val priorGeometry = if (flat != null) entries.allocatedGeometryBytes else 0L
            work += entries.append(entry)
            if (flat != null) {
                contiguousBytes += entries.allocatedGeometryBytes - priorGeometry
                if (priorTail != entries.postingPayloadBytes) {
                    replacedTailBytes += credit(flat.size, entries.postingPayloadBytes) - credit(flat.size, priorTail)
                }
            }
        }
        resize(lit, index + 1, capacity, previousSizeAndFlags)
        // Charge the bounded copy on append, outside funded reclamation.
        if (sizes.hasTwoAllocatedPages) work += sizes.materialize().size * 3L + 4L
        if (flat == null) {
            val promoted = promoteIfMutated(lit, index + 1, capacity, tail, availableWork - work)
            materializationWork += promoted
            work += promoted
        } else flat[index] = entry
        return work
    }

    private fun paidPrefix(lit: Int, capacity: Int): Boolean {
        if (capacity == 0) return true
        val start = seed.start(lit)
        val first = start ushr REPLACEMENT_SHIFT
        val last = (start + capacity - 1) ushr REPLACEMENT_SHIFT
        for (page in first..last) if (replacements[page] == null) return false
        return true
    }

    private fun promoteIfMutated(
        lit: Int,
        size: Int,
        capacity: Int,
        tail: NativeWatchEntries?,
        availableWork: Long,
    ): Long {
        if (availableWork < 0L || size > NATIVE_POSTING_SIZE || tail == null ||
            tail.size < NATIVE_MIN_TAIL_POSTINGS
        ) return 0L
        val pageIndex = lit ushr TAIL_SHIFT
        val slot = lit and TAIL_MASK
        var page = contiguous?.get(pageIndex)
        if (page?.states?.get(slot) == RESTORED_LIST ||
            !paidPrefix(lit, capacity) || tail.referenceSlots > MAX_TAIL_GEOMETRY
        ) return 0L
        val newCapacity = promoteFlatCapacity(size)
        val entryBytes = newCapacity.toLong() * Long.SIZE_BYTES
        val tailCredit = credit(newCapacity, tail.postingPayloadBytes)
        val geometryBytes = tail.splitDirectoryGeometryBytes
        val storageBytes = entryBytes + geometryBytes
        val entriesWork = newCapacity * 2L + size + 4L + tail.pageGeometryWork
        var work = 0L
        if (page == null) {
            val count = minOf(TAIL_SIZE, literalCount - (pageIndex shl TAIL_SHIFT))
            val newDirectory = contiguous == null
            val directoryBytes = if (newDirectory) holderCount.toLong() * Long.SIZE_BYTES else 0L
            val pageBytes = contiguousPageBytes(count)
            work = (if (newDirectory) holderCount * 2L + 4L else 0L) + count * 4L + 8L
            val trackerBytes = directoryBytes + pageBytes
            if (!fitsAdmission(trackerBytes + storageBytes, tailCredit) ||
                work + entriesWork > availableWork
            ) return 0L
            val directory = contiguous ?: arrayOfNulls<ContiguousPage>(holderCount)
            page = ContiguousPage(count)
            directory[pageIndex] = page
            contiguous = directory
            contiguousPageCount++
            contiguousBytes += trackerBytes
        } else if (!fitsAdmission(storageBytes, tailCredit) || entriesWork > availableWork) return 0L
        val entries = LongArray(newCapacity)
        for (index in 0 until size) entries[index] = this[lit, index]
        tail.retainPageGeometry()
        page.states[slot] = PROMOTED_LIST
        page.active++
        page.entries[slot] = entries
        contiguousBytes += storageBytes
        replacedTailBytes += tailCredit
        promotedLists++
        return work + entriesWork
    }

    private fun prepareFlatAppend(
        lit: Int,
        flat: LongArray,
        size: Int,
        capacity: Int,
        tail: NativeWatchEntries?,
        newGeometry: Long,
    ): Long {
        val page = checkNotNull(contiguous?.get(lit ushr TAIL_SHIFT))
        val slot = lit and TAIL_MASK
        val growFlat = size == flat.size
        val grown = if (growFlat) minOf(NATIVE_POSTING_SIZE, flat.size * 2) else flat.size
        val newBytes = if (growFlat) grown.toLong() * Long.SIZE_BYTES else 0L
        val oldBytes = if (growFlat) flat.size.toLong() * Long.SIZE_BYTES else 0L
        val oldGeometry = if (newGeometry != 0L) tail?.allocatedGeometryBytes ?: 0L else 0L
        val tailBytes = tail?.postingPayloadBytes ?: 0L
        val creditIncrease = credit(grown, tailBytes) - credit(flat.size, tailBytes)
        // Fund both copies against the same physical capacity even when one append needs them together.
        if (grown <= size || !fitsAdmission(newBytes + newGeometry, oldBytes + oldGeometry + creditIncrease)) {
            return restoreSplit(lit, flat, size, capacity, page, slot)
        }
        if (!growFlat) return 0L
        page.entries[slot] = flat.copyOf(grown)
        contiguousBytes += newBytes - oldBytes
        replacedTailBytes += creditIncrease
        return grown * 2L + flat.size + 4L
    }

    fun trimAfterFalseSweep(lit: Int, availableWork: Long): Long {
        val page = contiguous?.get(lit ushr TAIL_SHIFT) ?: return 0L
        val slot = lit and TAIL_MASK
        val flat = page.entries[slot] ?: return 0L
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
        val tailBytes = tail(lit)?.postingPayloadBytes ?: 0L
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
        val overflow = tail(lit)
        val credit = credit(flat.size, overflow?.postingPayloadBytes ?: 0L)
        val geometryBytes = overflow?.allocatedGeometryBytes ?: 0L
        val restoreWork = (overflow?.restorePagePayload(flat, capacity) ?: 0L) + prefix * 2L + 4L
        // A live list that outgrew its allocation stays split until it empties.
        page.states[slot] = RESTORED_LIST
        restoredLists++
        releaseContiguous(page, slot)
        contiguousBytes -= geometryBytes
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

    fun removalWork(lit: Int): Long = removalWork(tail(lit), capacity(lit))

    private fun removalWork(tail: NativeWatchEntries?, capacity: Int): Long {
        if (tail == null) return 1L
        val directoryWork = if (smallTails == null && tail.size <= 1) 3L else 0L
        if (capacity == 0) return tail.removalWork + directoryWork
        return directoryWork + if (tail.size > 0) tail.removalWork + 2L else 4L
    }

    fun removalScratchBytes(lit: Int): Long =
        if (size(lit) - 1 == capacity(lit)) 0L else sizes.unallocatedPageBytes(lit)

    fun removeLast(lit: Int) {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        removeLast(lit, capacity, previousSizeAndFlags, tail(lit))
    }

    // The scan starts after retirement compaction and can only shrink this literal's list.
    fun swapRemoveScanned(lit: Int, index: Int, size: Int, capacity: Int, flat: LongArray?): Long {
        val tail = tail(lit)
        var work = removalWork(tail, capacity) + 4L
        val last = size - 1
        if (index < capacity) {
            work += prefixWriteWork(lit, index)
            this[lit, index] = flat?.get(last) ?: this[lit, last]
        } else if (flat != null) {
            flat[index] = flat[last]
        } else {
            val entries = checkNotNull(tail)
            entries[index - capacity] = entries[last - capacity]
        }
        removeLast(lit, capacity, size, tail)
        return work
    }

    private fun removeLast(lit: Int, capacity: Int, previousSizeAndFlags: Int, tail: NativeWatchEntries?) {
        val size = previousSizeAndFlags and Int.MAX_VALUE
        if (tail != null) {
            if (size > capacity) {
                val credited = tail.replacesPostingPayload
                val priorTail = if (credited) tail.postingPayloadBytes else 0L
                tail.removeLast()
                if (credited && priorTail != tail.postingPayloadBytes) {
                    val words = checkNotNull(borrowContiguous(lit)).size
                    replacedTailBytes += credit(words, tail.postingPayloadBytes) - credit(words, priorTail)
                }
            } else releasePrefix(lit, tail, size - 1, size)
            if (size == 1 || capacity != 0) releaseEmptyTail(lit, tail)
        }
        resize(lit, size - 1, capacity, previousSizeAndFlags)
        if (size == 1) clearContiguous(lit)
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
            val credited = tail.replacesPostingPayload
            val priorTail = if (credited) tail.postingPayloadBytes else 0L
            tail.truncateTo(maxOf(0, count - capacity))
            if (credited && priorTail != tail.postingPayloadBytes) {
                val words = checkNotNull(borrowContiguous(lit)).size
                replacedTailBytes += credit(words, tail.postingPayloadBytes) - credit(words, priorTail)
            }
            releasePrefix(lit, tail, count, minOf(size(lit), capacity))
            releaseEmptyTail(lit, tail)
        }
        resize(lit, count)
        if (count == 0) clearContiguous(lit)
    }

    private fun releasePrefix(lit: Int, tail: NativeWatchEntries, start: Int, end: Int) {
        if (start >= end) return
        val base = seed.start(lit)
        val flat = borrowContiguous(lit)
        for (index in start until end) {
            if (isLearned(flat?.get(index) ?: initialAt(lit, base + index))) tail.learnedPrefixSize--
        }
    }

    private fun releaseEmptyTail(lit: Int, tail: NativeWatchEntries) {
        if (tail.size != 0 || tail.learnedPrefixSize != 0) return
        contiguousBytes -= tail.allocatedGeometryBytes
        clearTail(lit)
    }

    fun prepareReclamationStorage(budget: ReclamationPreparation) {
        val pagedSizes = !sizes.isDense
        var sizePageBytes = 0L
        for (lit in 0 until literalCount) {
            budget.visit()
            val tail = tail(lit)
            val bytes = capacity(lit).toLong() * Long.SIZE_BYTES + (tail?.primitiveBytes ?: 0L)
            val refs = tail?.referenceSlots ?: 0L
            if (bytes != 0L) budget.atomic(bytes + refs, bytes + refs * Long.SIZE_BYTES)
            if (pagedSizes && sizePageBytes == 0L && (tail?.learnedPrefixSize ?: 0) > 0 && size(lit) == capacity(lit)) {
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
        const val REPLACEMENT_SHIFT = 7
        const val REPLACEMENT_SIZE = 1 shl REPLACEMENT_SHIFT
        const val REPLACEMENT_MASK = REPLACEMENT_SIZE - 1

        // One retirement bit per literal fits in a single word for the page.
        const val TAIL_SHIFT = 6
        const val TAIL_SIZE = 1 shl TAIL_SHIFT
        const val TAIL_MASK = TAIL_SIZE - 1
        const val PROMOTED_LIST: Byte = 1
        const val RESTORED_LIST: Byte = -1
        const val MAX_TAIL_GEOMETRY = NATIVE_POSTING_SIZE / 8 + 1L

        // Reserve one restored payload, final page slack and its reference directory.
        const val MAX_RESTORE_OVERLAP =
            (NATIVE_POSTING_SIZE + NATIVE_MIN_TAIL_POSTINGS + MAX_TAIL_GEOMETRY) * Long.SIZE_BYTES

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

// Bit 31 of the low word flags binary clauses so BCP handles them directly from the inline blocker without
// dereferencing clause storage or watch positions; bit 63 stays free for replacement-page presence.
internal const val NATIVE_WATCH_BINARY_BIT: Int = Int.MIN_VALUE

internal fun packNativeWatch(handle: Int, blocker: Int, binary: Boolean = false): Long =
    (blocker.toLong() shl 32) or ((if (binary) handle or NATIVE_WATCH_BINARY_BIT else handle).toLong() and 0xFFFF_FFFFL)
