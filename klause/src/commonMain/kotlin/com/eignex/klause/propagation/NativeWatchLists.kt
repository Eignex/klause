package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation

// Each literal borrows its original source range. Mutations use private replacement pages and overflow.
internal class NativeWatchLists(private val seed: NativeWatchSeed) {
    constructor(factors: Array<out Factor>, literalCount: Int) : this(NativeWatchSeed(factors, literalCount))

    val literalCount: Int get() = seed.literalCount
    private val baseCount: Int get() = seed.baseCount
    private val replacements = arrayOfNulls<LongArray>(seed.pageCount)
    private var replacementValues = 0L

    // Lengths and learned sidecars have independent lifetimes even when they share a directory entry.
    private class HeaderPage {
        var lengths: IntArray? = null
        var tails: Array<NativeWatchEntries?>? = null
        var changedLengths = 0
        var tailCount = 0
    }

    private val headers = arrayOfNulls<HeaderPage>(((literalCount.toLong() + HEADER_MASK) ushr HEADER_SHIFT).toInt())

    private fun header(lit: Int): HeaderPage? = headers[lit ushr HEADER_SHIFT]

    private fun openHeader(lit: Int): HeaderPage = HeaderPage().also { headers[lit ushr HEADER_SHIFT] = it }

    private fun headerCapacity(lit: Int): Int = minOf(HEADER_SIZE, literalCount - (lit and HEADER_MASK.inv()))

    private fun endsHeader(lit: Int): Boolean = lit and HEADER_MASK == HEADER_MASK || lit == literalCount - 1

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

    fun size(lit: Int): Int = header(lit)?.lengths?.let { it[lit and HEADER_MASK] and Int.MAX_VALUE } ?: capacity(lit)

    fun size(lit: Int, capacity: Int): Int {
        val lengths = headers[lit ushr HEADER_SHIFT]?.lengths ?: return capacity
        return lengths[lit and HEADER_MASK] and Int.MAX_VALUE
    }

    fun holdsRetired(lit: Int): Boolean {
        val page = header(lit) ?: return false
        return (page.lengths?.get(lit and HEADER_MASK) ?: 0) < 0 || tail(lit, page)?.holdsRetired == true
    }

    fun markRootSourceRetired(lit: Int): Long {
        val capacity = capacity(lit)
        val page = header(lit)
        val size = page?.lengths?.get(lit and HEADER_MASK) ?: capacity
        if (size <= 0) return 0L
        return writeLength(lit, page, capacity, size or Int.MIN_VALUE)
    }

    // A learned posting has a sidecar even when it occupies a reserved source slot.
    fun markLearnedRetired(lit: Int) {
        tail(lit)?.holdsRetired = true
    }

    fun clearRetired(lit: Int) {
        val page = header(lit) ?: return
        val value = page.lengths?.get(lit and HEADER_MASK) ?: 0
        if (value < 0) writeLength(lit, page, capacity(lit), value and Int.MAX_VALUE)
        tail(lit, page)?.holdsRetired = false
    }

    private fun writeLength(lit: Int, present: HeaderPage?, capacity: Int, value: Int): Long {
        val slot = lit and HEADER_MASK
        val page = present ?: if (value == capacity) return 0L else openHeader(lit)
        val lengths = page.lengths ?: run {
            if (value == capacity) return 0L
            val base = lit - slot
            val fresh = IntArray(headerCapacity(lit)) { seed.capacity(base + it) }
            fresh[slot] = value
            page.lengths = fresh
            page.changedLengths = 1
            return lengthPageWork(fresh.size) + if (present == null) HEADER_OPEN_WORK else 0L
        }
        val previous = lengths[slot]
        lengths[slot] = value
        if (previous == capacity && value != capacity) page.changedLengths++
        if (previous != capacity && value == capacity && --page.changedLengths == 0) {
            page.lengths = null
            releaseHeaderIfEmpty(lit, page)
        }
        return 0L
    }

    private fun releaseHeaderIfEmpty(lit: Int, page: HeaderPage) {
        if (page.lengths == null && page.tails == null) headers[lit ushr HEADER_SHIFT] = null
    }

    private fun tail(lit: Int, page: HeaderPage? = header(lit)): NativeWatchEntries? =
        page?.tails?.get(lit and HEADER_MASK)

    private fun installTail(lit: Int, page: HeaderPage, tail: NativeWatchEntries): Long {
        val present = page.tails
        val tails = present ?: arrayOfNulls<NativeWatchEntries>(headerCapacity(lit)).also { page.tails = it }
        tails[lit and HEADER_MASK] = tail
        page.tailCount++
        return if (present == null) tails.size + 5L else 3L
    }

    fun retirementEpoch(lit: Int): Int = tail(lit)?.retirementEpoch ?: 0

    // A list can hold learned rows only if appending one has installed its sidecar.
    fun setRetirementEpoch(lit: Int, epoch: Int) {
        tail(lit)?.retirementEpoch = epoch
    }

    operator fun get(lit: Int, index: Int): Long {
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
                if (isLearned(initialAt(lit, offset))) tail.learnedPrefixSize--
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
        val capacity = capacity(lit)
        if (index < capacity) setInitial(lit, seed.start(lit) + index, entry)
        else checkNotNull(tail(lit))[index - capacity] = entry
    }

    private fun isLearned(entry: Long): Boolean = entry.toInt() >= baseCount

    fun append(lit: Int, entry: Long): Long {
        val capacity = capacity(lit)
        val present = header(lit)
        val page = present ?: openHeader(lit)
        val previousSizeAndFlags = page.lengths?.get(lit and HEADER_MASK) ?: capacity
        val index = previousSizeAndFlags and Int.MAX_VALUE
        var work = if (present == null) HEADER_OPEN_WORK else 0L
        var tail = tail(lit, page)
        if (tail == null && (index >= capacity || isLearned(entry))) {
            tail = NativeWatchEntries(capacity)
            work += installTail(lit, page, tail)
        }
        if (index < capacity) {
            if (prefixWriteScratchBytes(lit, index) != 0L) work++
            setInitial(lit, seed.start(lit) + index, entry)
            if (isLearned(entry)) {
                checkNotNull(tail).learnedPrefixSize++
                work += 2L
            }
            work++
        } else work += checkNotNull(tail).append(entry)
        return work + writeLength(lit, page, capacity, (index + 1) or (previousSizeAndFlags and Int.MIN_VALUE))
    }

    fun removalWork(lit: Int): Long {
        val capacity = capacity(lit)
        val page = header(lit)
        val opening = if (page?.lengths == null) lengthOpeningWork(lit, page) else 0L
        val tail = tail(lit, page) ?: return opening + 1L
        val directoryWork = if (tail.size <= 1) 3L else 0L
        if (capacity == 0) return opening + tail.removalWork + directoryWork
        return opening + directoryWork + if (tail.size > 0) tail.removalWork + 2L else 4L
    }

    fun removalScratchBytes(lit: Int): Long {
        val page = header(lit)
        if (page?.lengths != null) return 0L
        return lengthPageBytes(lit) + if (page == null) HEADER_BYTES else 0L
    }

    fun removeLast(lit: Int) {
        val capacity = capacity(lit)
        val page = header(lit)
        val previousSizeAndFlags = page?.lengths?.get(lit and HEADER_MASK) ?: capacity
        val size = previousSizeAndFlags and Int.MAX_VALUE
        val tail = tail(lit, page)
        resize(lit, page, size - 1, capacity, previousSizeAndFlags)
        if (tail != null) {
            if (size > capacity) tail.removeLast()
            else releasePrefix(lit, tail, size - 1, size)
            if (size == 1 || capacity != 0) releaseEmptyTail(lit, checkNotNull(page), tail)
        }
    }

    fun truncationWork(lit: Int, count: Int): Long {
        val capacity = capacity(lit)
        val page = header(lit)
        val lengths = page?.lengths
        val opening = if (lengths == null && count != capacity) lengthOpeningWork(lit, page) else 0L
        val tail = tail(lit, page) ?: return opening + 1L
        val size = lengths?.let { it[lit and HEADER_MASK] and Int.MAX_VALUE } ?: capacity
        val prefixRemoved = (minOf(size, capacity) - count).coerceAtLeast(0)
        val directoryWork = if (count <= capacity) 3L else 0L
        return opening + tail.truncationWork(maxOf(0, count - capacity)) + prefixRemoved * 2L + 2L + directoryWork
    }

    fun truncateTo(lit: Int, count: Int) {
        val capacity = capacity(lit)
        val page = header(lit)
        val previousSizeAndFlags = page?.lengths?.get(lit and HEADER_MASK) ?: capacity
        val tail = tail(lit, page)
        resize(lit, page, count, capacity, previousSizeAndFlags)
        if (tail != null) {
            tail.truncateTo(maxOf(0, count - capacity))
            releasePrefix(lit, tail, count, minOf(previousSizeAndFlags and Int.MAX_VALUE, capacity))
            releaseEmptyTail(lit, checkNotNull(page), tail)
        }
    }

    private fun resize(lit: Int, page: HeaderPage?, size: Int, capacity: Int, previousSizeAndFlags: Int) {
        val flags = if (size == 0) 0 else previousSizeAndFlags and Int.MIN_VALUE
        writeLength(lit, page, capacity, size or flags)
    }

    private fun releasePrefix(lit: Int, tail: NativeWatchEntries, start: Int, end: Int) {
        val base = seed.start(lit)
        for (index in start until end) if (isLearned(initialAt(lit, base + index))) tail.learnedPrefixSize--
    }

    private fun releaseEmptyTail(lit: Int, page: HeaderPage, tail: NativeWatchEntries) {
        if (tail.size != 0 || tail.learnedPrefixSize != 0) return
        checkNotNull(page.tails)[lit and HEADER_MASK] = null
        if (--page.tailCount == 0) {
            page.tails = null
            releaseHeaderIfEmpty(lit, page)
        }
    }

    private fun lengthOpeningWork(lit: Int, page: HeaderPage?): Long =
        lengthPageWork(headerCapacity(lit)) + if (page == null) HEADER_OPEN_WORK else 0L

    private fun lengthPageWork(length: Int): Long = length * 4L + 4L

    private fun lengthPageBytes(lit: Int): Long = headerCapacity(lit).toLong() * Int.SIZE_BYTES

    fun prepareReclamationStorage(budget: ReclamationPreparation) {
        var lengthSlots = 0
        for (lit in 0 until literalCount) {
            budget.visit()
            val tail = tail(lit)
            val bytes = capacity(lit).toLong() * Long.SIZE_BYTES + (tail?.primitiveBytes ?: 0L)
            val refs = tail?.referenceSlots ?: 0L
            if (bytes != 0L) budget.atomic(bytes + refs, bytes + refs * Long.SIZE_BYTES)
            if (lengthSlots == 0 && (tail?.learnedPrefixSize ?: 0) > 0 && size(lit) == capacity(lit)) {
                // Earlier truncations can return this page to defaults before the refilled slot shrinks.
                lengthSlots = headerCapacity(lit)
            }
            if (lengthSlots != 0 && endsHeader(lit)) {
                budget.atomic(lengthPageWork(lengthSlots), lengthSlots.toLong() * Int.SIZE_BYTES)
                lengthSlots = 0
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
        sample.ownedReferences(headers, headers.size.toLong(), true)
        var bytes = seed.primitiveBytes + replacementBytes
        var postings = 0L
        var protectedTails = false
        var protectedSizes = false
        for (lit in 0 until literalCount) {
            sample.step()
            val page = header(lit)
            val capacity = capacity(lit)
            val value = page?.lengths?.get(lit and HEADER_MASK) ?: capacity
            postings += value and Int.MAX_VALUE
            val tail = tail(lit, page)
            val retained = if (tail == null) false else {
                bytes += tail.primitiveBytes
                tail.sharingMemory(sample, prefixProtected(lit, tail, sample, protected), protected)
            }
            protectedTails = protectedTails || retained
            protectedSizes = protectedSizes || (value != capacity && (capacity != 0 || retained))
            if (endsHeader(lit)) {
                if (page != null) bytes += observeHeader(page, sample, protectedSizes, protectedTails)
                protectedSizes = false
                protectedTails = false
            }
        }
        sample.record(mapOf("sessionWatchEntries" to postings))
        return bytes
    }

    private fun observeHeader(
        page: HeaderPage,
        sample: SharingMemoryObservation,
        protectedSizes: Boolean,
        protectedTails: Boolean,
    ): Long {
        val protected = protectedSizes || protectedTails
        sample.owned(page, HEADER_PRIMITIVE_BYTES, protected)
        sample.ownedReferences(page, 2L, protected)
        val lengths = page.lengths
        val bytes = (lengths?.size ?: 0).toLong() * Int.SIZE_BYTES
        if (lengths != null) sample.owned(lengths, bytes, protectedSizes)
        page.tails?.let { sample.ownedReferences(it, it.size.toLong(), protectedTails) }
        return HEADER_PRIMITIVE_BYTES + bytes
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
        const val HEADER_SHIFT = 6
        const val HEADER_SIZE = 1 shl HEADER_SHIFT
        const val HEADER_MASK = HEADER_SIZE - 1
        const val HEADER_OPEN_WORK = 6L
        const val HEADER_PRIMITIVE_BYTES = 2L * Int.SIZE_BYTES
        const val HEADER_BYTES = HEADER_PRIMITIVE_BYTES + 2L * Long.SIZE_BYTES
    }
}

internal fun packNativeWatch(handle: Int, blocker: Int): Long =
    (blocker.toLong() shl 32) or (handle.toLong() and 0xFFFF_FFFFL)
