package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation

// Each literal borrows its original source range. Mutations use private replacement pages and overflow.
internal class NativeWatchLists(private val seed: NativeWatchSeed, diagnosticContiguous: Boolean = false) {
    constructor(factors: Array<out Factor>, literalCount: Int) : this(NativeWatchSeed(factors, literalCount))

    val literalCount: Int get() = seed.literalCount
    private val baseCount: Int get() = seed.baseCount
    private val sizes = PagedPropagationInts(literalCount)
    private val replacements = arrayOfNulls<LongArray>(seed.pageCount)
    private var replacementValues = 0L
    // Restrict the attribution run to small models. Production admission needs a per-session budget.
    private val contiguous = if (diagnosticContiguous && literalCount <= 4_096) {
        arrayOfNulls<LongArray>(literalCount)
    } else null
    private val appendCounts = contiguous?.let { ByteArray(literalCount) }
    var promotedLists = 0L
        private set
    var promotionsWithOverflow = 0L
        private set

    fun borrowContiguous(lit: Int): LongArray? = contiguous?.get(lit)

    private class TailPage(size: Int) {
        val entries = arrayOfNulls<NativeWatchEntries>(size)
        var used = 0
    }

    private val smallTails = if (literalCount <= TAIL_SIZE) arrayOfNulls<NativeWatchEntries>(literalCount) else null
    private val tailPages: Array<TailPage?> = if (smallTails != null) emptyArray() else arrayOfNulls<TailPage>(
        ((literalCount.toLong() + TAIL_MASK) ushr TAIL_SHIFT).toInt(),
    )

    private fun initialAt(lit: Int, offset: Int): Long {
        val replacement = replacements[offset ushr NATIVE_POSTING_SHIFT]?.get(offset and NATIVE_POSTING_MASK) ?: 0L
        return if (replacement == 0L) seed.posting(lit, offset) else replacement and Long.MAX_VALUE
    }

    private fun setInitial(lit: Int, offset: Int, entry: Long) {
        val index = offset ushr NATIVE_POSTING_SHIFT
        val page = replacements[index] ?: run {
            if (seed.posting(lit, offset) == entry) return
            LongArray(seed.pageSize(index)).also {
                replacements[index] = it
                replacementValues += it.size
            }
        }
        // Valid packed watches have a nonnegative blocker and leave the high bit free.
        page[offset and NATIVE_POSTING_MASK] = entry or Long.MIN_VALUE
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
    fun scanPosting(lit: Int, index: Int, sourceStart: Int, capacity: Int): Long =
        if (index < capacity) initialAt(lit, sourceStart + index) else overflowAt(lit, index - capacity)

    private fun overflowAt(lit: Int, index: Int): Long = checkNotNull(tail(lit))[index]

    fun prefixWriteWork(lit: Int, index: Int): Long {
        if (index >= capacity(lit)) return 0L
        return (if (tail(lit) == null) 0L else 4L) +
            if (prefixWriteScratchBytes(lit, index) == 0L) 0L else 1L
    }

    fun prefixWriteScratchBytes(lit: Int, index: Int): Long {
        if (index >= capacity(lit)) return 0L
        val page = (seed.start(lit) + index) ushr NATIVE_POSTING_SHIFT
        return if (replacements[page] == null) seed.pageSize(page).toLong() * Long.SIZE_BYTES else 0L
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

    fun append(lit: Int, entry: Long): Long {
        val capacity = capacity(lit)
        val previousSizeAndFlags = sizeAndFlags(lit, capacity)
        val index = previousSizeAndFlags and Int.MAX_VALUE
        var work = 0L
        val flat = borrowContiguous(lit)
        var tail = tail(lit)
        if (tail == null && (index >= capacity || isLearned(entry))) {
            tail = NativeWatchEntries(capacity)
            if (flat != null) tail.retainPageGeometry()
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
        } else work += checkNotNull(tail).append(entry)
        resize(lit, index + 1, capacity, previousSizeAndFlags)
        // Charge the bounded copy on append, outside funded reclamation.
        if (sizes.hasTwoAllocatedPages) work += sizes.materialize().size * 3L + 4L
        if (flat == null) promoteIfMutated(lit, index + 1, capacity, tail)
        else appendContiguous(lit, index, flat, entry)
        return work
    }

    private fun promoteIfMutated(lit: Int, size: Int, capacity: Int, tail: NativeWatchEntries?) {
        val lists = contiguous ?: return
        val counts = checkNotNull(appendCounts)
        if (counts[lit].toInt() < 8) {
            counts[lit]++
            if (counts[lit].toInt() < 8) return
        }
        val start = seed.start(lit)
        // A paid page never releases during this session. Its prefix charge stays zero even after copying.
        if (capacity > 0) {
            val first = start ushr NATIVE_POSTING_SHIFT
            val last = (start + capacity - 1) ushr NATIVE_POSTING_SHIFT
            for (page in first..last) if (replacements[page] == null) return
        }
        val entries = LongArray(maxOf(16, size))
        for (index in 0 until size) entries[index] = this[lit, index]
        tail?.retainPageGeometry()
        lists[lit] = entries
        promotedLists++
        if (size > capacity) promotionsWithOverflow++
    }

    private fun appendContiguous(lit: Int, index: Int, flat: LongArray, entry: Long) {
        val entries = if (index < flat.size) flat else {
            val grown = minOf(Int.MAX_VALUE.toLong(), flat.size * 2L).toInt()
            flat.copyOf(maxOf(index + 1, grown)).also { checkNotNull(contiguous)[lit] = it }
        }
        entries[index] = entry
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
            if (size > capacity) tail.removeLast()
            else releasePrefix(lit, tail, size - 1, size)
            if (size == 1 || capacity != 0) releaseEmptyTail(lit, tail)
        }
        resize(lit, size - 1, capacity, previousSizeAndFlags)
        if (size == 1) contiguous?.set(lit, null)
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
        if (count == 0) contiguous?.set(lit, null)
    }

    private fun releasePrefix(lit: Int, tail: NativeWatchEntries, start: Int, end: Int) {
        val base = seed.start(lit)
        val flat = borrowContiguous(lit)
        for (index in start until end) {
            if (isLearned(flat?.get(index) ?: initialAt(lit, base + index))) tail.learnedPrefixSize--
        }
    }

    private fun releaseEmptyTail(lit: Int, tail: NativeWatchEntries) {
        if (tail.size == 0 && tail.learnedPrefixSize == 0) clearTail(lit)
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
        contiguous?.let { sample.ownedReferences(it, it.size.toLong(), true) }
        appendCounts?.let {
            sample.owned(it, it.size.toLong(), true)
            bytes += it.size
        }
        var postings = 0L
        var protectedPage = false
        var protectedSizes = false
        for (lit in 0 until literalCount) {
            sample.step()
            postings += size(lit)
            val tail = tail(lit)
            val flat = borrowContiguous(lit)
            if (flat != null) {
                val capacityBytes = flat.size.toLong() * Long.SIZE_BYTES
                sample.owned(flat, capacityBytes, true)
                bytes += capacityBytes
            }
            val retained = if (tail == null) false else {
                bytes += tail.observedBytes
                tail.sharingMemory(sample, flat != null || prefixProtected(lit, tail, sample, protected), protected)
            }
            protectedPage = protectedPage || retained
            protectedSizes = protectedSizes || (sizes[lit] != 0 && (capacity(lit) != 0 || retained))
            if (sizes.endsPage(lit)) {
                sizes.observePage(lit, sample, protectedSizes)
                protectedSizes = false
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
            val entry = initialAt(lit, seed.start(lit) + index)
            if (isLearned(entry) && protected(entry)) return true
        }
        return false
    }

    private companion object {
        const val TAIL_SHIFT = 6
        const val TAIL_SIZE = 1 shl TAIL_SHIFT
        const val TAIL_MASK = TAIL_SIZE - 1
    }
}

internal fun packNativeWatch(handle: Int, blocker: Int): Long =
    (blocker.toLong() shl 32) or (handle.toLong() and 0xFFFF_FFFFL)
