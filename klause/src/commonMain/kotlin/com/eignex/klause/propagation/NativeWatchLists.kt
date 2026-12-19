package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation

// Each literal borrows its original source range. Mutations use private replacement pages and overflow.
internal class NativeWatchLists(private val seed: NativeWatchSeed) {
    constructor(factors: Array<out Factor>, literalCount: Int) : this(NativeWatchSeed(factors, literalCount))

    val literalCount: Int get() = seed.literalCount
    private val baseCount: Int get() = seed.baseCount
    private val sizes = PagedPropagationInts(literalCount)
    private val replacementPageCount = ((seed.postingCount + REPLACEMENT_MASK) ushr REPLACEMENT_SHIFT).toInt()
    private val replacements = arrayOfNulls<LongArray>(replacementPageCount)
    private var replacementValues = 0L

    private fun replacementPageSize(page: Int): Int =
        minOf(REPLACEMENT_SIZE.toLong(), seed.postingCount - (page.toLong() shl REPLACEMENT_SHIFT)).toInt()
    private class ContiguousPage(size: Int) {
        val entries = arrayOfNulls<LongArray>(size)
        val states = ByteArray(size)
        var active = 0
    }

    private val holderCount = ((literalCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt()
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

    fun borrowContiguous(lit: Int): LongArray? =
        contiguous?.get(lit ushr TAIL_SHIFT)?.entries?.get(lit and TAIL_MASK)

    private fun credit(words: Int, tailBytes: Long): Long = minOf(words.toLong() * Long.SIZE_BYTES, tailBytes)

    private fun fitsCopy(newBytes: Long): Boolean =
        contiguousBytes + newBytes <= CONTIGUOUS_COPY_LIMIT - MAX_RESTORE_OVERLAP

    private fun fitsAdmission(newBytes: Long, released: Long): Boolean =
        fitsCopy(newBytes) && contiguousBytes - replacedTailBytes + newBytes - released <= CONTIGUOUS_BYTE_BUDGET

    private class TailPage(size: Int) {
        val entries = arrayOfNulls<NativeWatchEntries>(size)
        var used = 0
    }

    private val smallTails = if (literalCount <= TAIL_SIZE) arrayOfNulls<NativeWatchEntries>(literalCount) else null
    private val tailPages: Array<TailPage?> = if (smallTails != null) emptyArray() else arrayOfNulls<TailPage>(
        holderCount,
    )

    private fun initialAt(lit: Int, offset: Int): Long {
        val replacement = replacements[offset ushr REPLACEMENT_SHIFT]?.get(offset and REPLACEMENT_MASK) ?: 0L
        return if (replacement == 0L) seed.posting(lit, offset) else replacement and Long.MAX_VALUE
    }

    private fun setInitial(lit: Int, offset: Int, entry: Long) {
        val index = offset ushr REPLACEMENT_SHIFT
        val page = replacements[index] ?: run {
            if (seed.posting(lit, offset) == entry) return
            LongArray(replacementPageSize(index)).also {
                replacements[index] = it
                replacementValues += it.size
            }
        }
        // Valid packed watches have a nonnegative blocker and leave the high bit free.
        page[offset and REPLACEMENT_MASK] = entry or Long.MIN_VALUE
    }

    private fun capacity(lit: Int): Int = seed.capacity(lit)

    fun sourceStart(lit: Int): Int = seed.start(lit)

    fun sourceCapacity(lit: Int, start: Int): Int = seed.start(lit + 1) - start

    private fun sizeAndFlags(lit: Int, capacity: Int): Int = sizes[lit] xor capacity

    private fun setSizeAndFlags(lit: Int, value: Int) {
        sizes[lit] = value xor capacity(lit)
    }

    fun size(lit: Int): Int = sizeAndFlags(lit, capacity(lit)) and Int.MAX_VALUE

    fun size(lit: Int, capacity: Int): Int = sizeAndFlags(lit, capacity) and Int.MAX_VALUE

    fun holdsRetired(lit: Int): Boolean = sizeAndFlags(lit, capacity(lit)) < 0 || tail(lit)?.holdsRetired == true

    fun markRootSourceRetired(lit: Int) {
        if (size(lit) != 0) setSizeAndFlags(lit, sizeAndFlags(lit, capacity(lit)) or Int.MIN_VALUE)
    }

    // A learned posting has a sidecar even when it occupies a reserved source slot.
    fun markLearnedRetired(lit: Int) {
        tail(lit)?.holdsRetired = true
    }

    fun clearRetired(lit: Int) {
        setSizeAndFlags(lit, size(lit))
        tail(lit)?.holdsRetired = false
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
        val offset = seed.start(lit) + index
        if (index < capacity(lit)) {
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

    private fun isLearned(entry: Long): Boolean = entry.toInt() >= baseCount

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
        if (availableWork < 0L || size > NATIVE_POSTING_SIZE || tail == null || tail.size < MIN_TAIL_POSTINGS) return 0L
        val pageIndex = lit ushr TAIL_SHIFT
        val slot = lit and TAIL_MASK
        var page = contiguous?.get(pageIndex)
        if (page?.states?.get(slot) == RESTORED_LIST ||
            !paidPrefix(lit, capacity) || tail.referenceSlots > MAX_TAIL_GEOMETRY
        ) return 0L
        val newCapacity = flatCapacity(size)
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
        val grown = if (growFlat) flatCapacity(size + 1) else flat.size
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
        val trimmed = flatCapacity(size)
        val released = flat.size - trimmed
        // A wide band between growth and shrink avoids copying on a bouncing list.
        if (released < maxOf(MIN_TAIL_POSTINGS, flat.size / 2)) return 0L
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
        val start = seed.start(lit)
        val prefix = minOf(size, capacity)
        for (index in 0 until prefix) setInitial(lit, start + index, flat[index])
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

    fun removalWork(lit: Int): Long {
        val tail = tail(lit) ?: return 1L
        val capacity = capacity(lit)
        val directoryWork = if (smallTails == null && tail.size <= 1) 3L else 0L
        if (capacity == 0) return tail.removalWork + directoryWork
        return directoryWork + if (tail.size > 0) tail.removalWork + 2L else 4L
    }

    fun removalScratchBytes(lit: Int): Long =
        if (size(lit) - 1 == capacity(lit)) 0L else sizes.unallocatedPageBytes(lit)

    fun removeLast(lit: Int) {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val size = previousSizeAndFlags and Int.MAX_VALUE
        val tail = tail(lit)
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

    fun sharingMemory(sample: SharingMemoryObservation, protected: (Long) -> Boolean): Long {
        seed.sharingMemory(sample)
        val replacementBytes = replacementValues * Long.SIZE_BYTES
        sample.ownedReferences(replacements, replacements.size.toLong(), true)
        for (page in replacements) {
            sample.step()
            if (page != null) sample.owned(page, page.size.toLong() * Long.SIZE_BYTES, true)
        }
        sizes.observeDirectory(sample)
        var bytes = seed.primitiveBytes + sizes.primitiveBytes + replacementBytes
        if (smallTails != null) sample.ownedReferences(smallTails, smallTails.size.toLong(), true)
        else sample.ownedReferences(tailPages, tailPages.size.toLong(), true)
        val directory = contiguous
        var postings = 0L
        var protectedPage = false
        var protectedSizes = false
        var protectedContiguousPage = false
        var protectedContiguousDirectory = false
        for (lit in 0 until literalCount) {
            sample.step()
            val size = size(lit)
            postings += size
            val tail = tail(lit)
            val holder = directory?.get(lit ushr TAIL_SHIFT)
            val slot = lit and TAIL_MASK
            val flat = holder?.entries?.get(slot)
            var flatProtected = false
            if (flat != null) {
                for (index in 0 until size) {
                    sample.step()
                    if (protected(flat[index])) {
                        flatProtected = true
                        break
                    }
                }
                val capacityBytes = flat.size.toLong() * Long.SIZE_BYTES
                sample.owned(flat, capacityBytes, flatProtected)
                bytes += capacityBytes
            }
            val retained = if (tail == null) false else {
                bytes += tail.observedBytes
                val prefixRequired = if (flat != null) flatProtected else prefixProtected(lit, tail, sample, protected)
                tail.sharingMemory(sample, prefixRequired, protected)
            }
            protectedPage = protectedPage || retained
            protectedSizes = protectedSizes || (sizes[lit] != 0 && (capacity(lit) != 0 || retained))
            if (holder != null && !protectedContiguousPage) {
                protectedContiguousPage = flatProtected ||
                    (holder.states[slot] == RESTORED_LIST &&
                        (retained || sourcePrefixProtected(lit, size, sample, protected)))
            }
            if (sizes.endsPage(lit)) {
                sizes.observePage(lit, sample, protectedSizes)
                protectedSizes = false
            }
            if (slot != TAIL_MASK && lit != literalCount - 1) continue
            if (holder != null) {
                sample.owned(holder, Int.SIZE_BYTES.toLong(), protectedContiguousPage)
                sample.ownedReferences(holder, 2L, protectedContiguousPage)
                sample.owned(holder.states, holder.states.size.toLong(), protectedContiguousPage)
                sample.ownedReferences(holder.entries, holder.entries.size.toLong(), protectedContiguousPage)
                bytes += holder.states.size + Int.SIZE_BYTES
                protectedContiguousDirectory = protectedContiguousDirectory || protectedContiguousPage
                protectedContiguousPage = false
            }
            if (smallTails == null) {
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
        if (directory != null) sample.ownedReferences(directory, directory.size.toLong(), protectedContiguousDirectory)
        sample.record(mapOf("sessionWatchEntries" to postings, "sessionContiguousPostingBytes" to contiguousBytes))
        return bytes
    }

    private fun sourcePrefixProtected(
        lit: Int,
        size: Int,
        sample: SharingMemoryObservation,
        protected: (Long) -> Boolean,
    ): Boolean {
        val base = seed.start(lit)
        for (index in 0 until minOf(size, capacity(lit))) {
            sample.step()
            if (protected(initialAt(lit, base + index))) return true
        }
        return false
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
            val entry = initialAt(lit, seed.start(lit) + index)
            if (isLearned(entry) && protected(entry)) return true
        }
        return false
    }

    private companion object {
        const val REPLACEMENT_SHIFT = 7
        const val REPLACEMENT_SIZE = 1 shl REPLACEMENT_SHIFT
        const val REPLACEMENT_MASK = REPLACEMENT_SIZE - 1
        const val TAIL_SHIFT = 6
        const val TAIL_SIZE = 1 shl TAIL_SHIFT
        const val TAIL_MASK = TAIL_SIZE - 1
        const val MIN_TAIL_POSTINGS = 16
        const val PROMOTED_LIST: Byte = 1
        const val RESTORED_LIST: Byte = -1
        const val MAX_TAIL_GEOMETRY = NATIVE_POSTING_SIZE / 8 + 1L

        // Admission charges extra retained capacity. Shrink can withdraw credit without funding a new copy.
        const val CONTIGUOUS_BYTE_BUDGET = 16L * NATIVE_POSTING_SIZE * Long.SIZE_BYTES
        const val CONTIGUOUS_COPY_LIMIT = CONTIGUOUS_BYTE_BUDGET * 4L

        // Reserve one restored payload, final page slack and its reference directory.
        const val MAX_RESTORE_OVERLAP = (NATIVE_POSTING_SIZE + MIN_TAIL_POSTINGS + MAX_TAIL_GEOMETRY) * Long.SIZE_BYTES

        fun flatCapacity(size: Int): Int = minOf(NATIVE_POSTING_SIZE, size + maxOf(MIN_TAIL_POSTINGS, size / 8))

        fun contiguousPageBytes(size: Int): Long =
            (size + 2L) * Long.SIZE_BYTES + size + Int.SIZE_BYTES
    }
}

internal fun packNativeWatch(handle: Int, blocker: Int): Long =
    (blocker.toLong() shl 32) or (handle.toLong() and 0xFFFF_FFFFL)
