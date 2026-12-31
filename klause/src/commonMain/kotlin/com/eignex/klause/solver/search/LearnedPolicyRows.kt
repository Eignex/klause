package com.eignex.klause.solver.search

import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList

// The policy columns every learned row store keeps, whichever engine owns the row's payload and watches.
internal object LearnedRowColumn {
    const val LBD = 0
    const val PERMANENT = 1
    const val TIER = 2
    const val BOOL_REASONS = 3
    const val STAGES = 4
    const val ORIGIN = 5
}

// The bits of [LearnedRowColumn.STAGES].
internal object LearnedRowStage {
    const val ASSERTED = 1
    const val CONSUMED = 2
    const val PENDING_ATTACH = 4
    const val RETIRED = 8
    const val PURE_BOOL = 16
    const val USED = 32
    const val MISMATCHED_LEVEL_PIN = 64
    const val RECHECK_QUEUED = 128
}

internal const val OWN_ORIGIN = -1

// The fixed-width policy columns of learned rows, by row index. A page goes with its last row.
internal open class LearnedPolicyRows(
    private val columns: Int,
    private val objectColumns: Boolean,
    reserve: Boolean = true,
) {
    private class Page(val index: Int, capacity: Int, stride: Int, objectColumns: Boolean) {
        var values = IntArray(capacity * stride)
        var propagators: Array<Any?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var payloads: Array<Any?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var retained = 0L
        var pending = 0L
        var nextRetired: Page? = null
    }

    private val stride: Int = columns + ADMISSION_INTS
    private var pages: Array<Page?> =
        arrayOf(if (reserve) Page(0, LEARNED_POLICY_INITIAL_ROWS, stride, objectColumns) else null)
    private var retiredHead: Page? = null
    private var retiredTail: Page? = null
    var size = 0
        private set
    private val rowBytes: Long get() = stride.toLong() * Int.SIZE_BYTES
    private val rowWork: Long get() = stride.toLong() + if (objectColumns) 2L else 0L
    val preparationWork: Long get() = LEARNED_POLICY_INITIAL_ROWS * rowWork * 2L + 16L
    val hasEmptyReservation: Boolean get() = size == 0 && pages[0] != null
    val hasRetiredRows: Boolean get() = retiredHead != null

    private fun pageAt(index: Int): Page? {
        val table = pages
        return if (index < table.size) table[index] else null
    }

    // Page 0 grows geometrically so small stores keep a compact footprint; subsequent pages allocate full capacity
    // once to avoid repeated copy-and-discard cycles as learned clauses accumulate.
    private fun targetCapacity(index: Int, required: Int): Int =
        if (index > 0) PAGE_SIZE else pageCapacityFor(required)

    private fun tableWork(index: Int): Long = if (index < pages.size) 0L else maxOf(index + 1, pages.size * 2) * 2L

    private fun allocationWork(index: Int, page: Page?, required: Int): Long = when {
        page == null -> targetCapacity(index, required) * rowWork * 2L + 8L
        required * stride > page.values.size -> {
            val capacity = page.values.size / stride
            targetCapacity(index, required) * rowWork * 2L + page.values.size +
                (if (objectColumns) capacity * 2L else 0L) + 8L
        }
        else -> 0L
    }

    val admissionWork: Long
        get() {
            val index = size ushr PAGE_SHIFT
            val base = if (objectColumns) 9L else 7L
            val page = pageAt(index)
            val required = (size and PAGE_MASK) + 1
            if (page != null && required * stride <= page.values.size) return base
            return base + tableWork(index) + allocationWork(index, page, required)
        }

    // The next admission's growth at one unit a row slot or table entry, 0 when its page has room.
    val growthWork: Long
        get() {
            val index = size ushr PAGE_SHIFT
            val page = pageAt(index)
            val required = (size and PAGE_MASK) + 1
            if (page != null && required * stride <= page.values.size) return 0L
            val held = if (page == null) 0 else page.values.size / stride
            return tableWork(index) + held + targetCapacity(index, required)
        }

    private fun ensurePage(index: Int, existing: Page?, required: Int): Page {
        if (existing == null) {
            val created = Page(index, targetCapacity(index, required), stride, objectColumns)
            if (index >= pages.size) pages = pages.copyOf(maxOf(index + 1, pages.size * 2))
            pages[index] = created
            return created
        }
        resize(existing, targetCapacity(index, required))
        return existing
    }

    private fun pageFor(index: Int, required: Int, allocated: (Long) -> Unit): Page {
        val page = pageAt(index)
        if (page != null && required * stride <= page.values.size) return page
        allocated(tableWork(index) + allocationWork(index, page, required))
        return ensurePage(index, page, required)
    }

    private fun resize(page: Page, capacity: Int) {
        page.values = page.values.copyOf(capacity * stride)
        if (objectColumns) {
            page.propagators = checkNotNull(page.propagators).copyOf(capacity)
            page.payloads = checkNotNull(page.payloads).copyOf(capacity)
        }
    }

    private fun readAdmission(values: IntArray, offset: Int): Long {
        val lo = values[offset + columns].toLong() and 0xFFFF_FFFFL
        val hi = values[offset + columns + 1].toLong()
        return (hi shl 32) or lo
    }

    private fun writeAdmission(values: IntArray, offset: Int, value: Long) {
        values[offset + columns] = value.toInt()
        values[offset + columns + 1] = (value ushr 32).toInt()
    }

    operator fun get(index: Int, column: Int): Int {
        val page = pageAt(index ushr PAGE_SHIFT)
        val slot = index and PAGE_MASK
        if (page == null || page.retained and (1L shl slot) == 0L) return when (column) {
            LearnedRowColumn.STAGES -> LearnedRowStage.RETIRED
            LearnedRowColumn.ORIGIN -> OWN_ORIGIN
            else -> 0
        }
        return page.values[slot * stride + column]
    }

    // The array holding live row `index`, with column `c` at `rowOffset(index) + c`. An admission can replace it.
    fun rowValues(index: Int): IntArray = checkNotNull(pageAt(index ushr PAGE_SHIFT)).values

    fun rowOffset(index: Int): Int = (index and PAGE_MASK) * stride

    operator fun set(index: Int, column: Int, value: Int) {
        checkNotNull(pageAt(index ushr PAGE_SHIFT)).values[(index and PAGE_MASK) * stride + column] = value
    }

    fun hasStage(index: Int, stage: Int): Boolean = this[index, LearnedRowColumn.STAGES] and stage != 0

    fun addStage(index: Int, stage: Int) {
        this[index, LearnedRowColumn.STAGES] = this[index, LearnedRowColumn.STAGES] or stage
    }

    // A released row reads as retired with no other stage set and has no slot to write.
    fun clearStage(index: Int, stage: Int) {
        if (!hasStage(index, stage)) return
        this[index, LearnedRowColumn.STAGES] = this[index, LearnedRowColumn.STAGES] and stage.inv()
    }

    fun admission(index: Int): Long = pageAt(index ushr PAGE_SHIFT)?.let { page ->
        val slot = index and PAGE_MASK
        if (page.retained and (1L shl slot) != 0L) readAdmission(page.values, slot * stride) else 0L
    } ?: 0L

    fun setAdmission(index: Int, value: Long) {
        val page = checkNotNull(pageAt(index ushr PAGE_SHIFT))
        writeAdmission(page.values, (index and PAGE_MASK) * stride, value)
    }

    fun propagator(index: Int): Any? = pageAt(index ushr PAGE_SHIFT)?.propagators
        ?.getOrNull(index and PAGE_MASK)

    fun setPropagator(index: Int, value: Any?) {
        checkNotNull(checkNotNull(pageAt(index ushr PAGE_SHIFT)).propagators)[index and PAGE_MASK] = value
    }

    fun payload(index: Int): Any? = pageAt(index ushr PAGE_SHIFT)?.payloads?.getOrNull(index and PAGE_MASK)

    fun setPayload(index: Int, value: Any?): Any? {
        val values = checkNotNull(checkNotNull(pageAt(index ushr PAGE_SHIFT)).payloads)
        val slot = index and PAGE_MASK
        val old = values[slot]
        values[slot] = value
        return old
    }

    fun add(stage: Int, lbd: Int, permanent: Boolean, origin: Int, admission: Long, value: Any?) {
        val pageIndex = size ushr PAGE_SHIFT
        val slot = size and PAGE_MASK
        val offset = slot * stride
        val existing = pageAt(pageIndex)
        val page = if (existing != null && offset < existing.values.size) {
            existing
        } else {
            ensurePage(pageIndex, existing, slot + 1)
        }
        val values = page.values
        page.retained = page.retained or (1L shl slot)
        if (stage != 0) values[offset + LearnedRowColumn.STAGES] = stage
        values[offset + LearnedRowColumn.LBD] = lbd
        values[offset + LearnedRowColumn.PERMANENT] = if (permanent) 1 else 0
        values[offset + LearnedRowColumn.TIER] = ClauseTier.UNSET.ordinal
        values[offset + LearnedRowColumn.ORIGIN] = origin
        writeAdmission(values, offset, admission)
        if (objectColumns) checkNotNull(page.propagators)[slot] = value
        size++
    }

    // Starts row [index] over for a new clause, every other column zero.
    fun renew(index: Int, lbd: Int, permanent: Boolean, admission: Long) {
        val row = rowValues(index)
        val at = rowOffset(index)
        row.fill(0, at, at + columns)
        row[at + LearnedRowColumn.LBD] = lbd
        row[at + LearnedRowColumn.PERMANENT] = if (permanent) 1 else 0
        row[at + LearnedRowColumn.ORIGIN] = OWN_ORIGIN
        writeAdmission(row, at, admission)
    }

    fun enqueueRetired(index: Int) {
        val page = checkNotNull(pageAt(index ushr PAGE_SHIFT))
        val bit = 1L shl (index and PAGE_MASK)
        check(page.pending and bit == 0L)
        if (page.pending == 0L) {
            if (retiredTail == null) retiredHead = page else checkNotNull(retiredTail).nextRetired = page
            retiredTail = page
        }
        page.pending = page.pending or bit
    }

    fun releaseRetired() {
        val page = checkNotNull(retiredHead)
        val slot = page.pending.countTrailingZeroBits()
        page.pending = page.pending and (1L shl slot).inv()
        releaseSlot(page, slot)
        if (page.pending == 0L) {
            retiredHead = page.nextRetired
            page.nextRetired = null
            if (retiredHead == null) retiredTail = null
        }
    }

    fun resetRetirements(): Long {
        var work = 2L
        while (true) {
            val page = retiredHead ?: break
            retiredHead = page.nextRetired
            page.pending = 0L
            page.nextRetired = null
            work += 2L
        }
        retiredTail = null
        return work
    }

    fun releaseEmptyReservation() {
        check(size == 0)
        pages[0] = null
    }

    fun release(index: Int) {
        val page = pageAt(index ushr PAGE_SHIFT) ?: return
        check(page.pending and (1L shl (index and PAGE_MASK)) == 0L)
        releaseSlot(page, index and PAGE_MASK)
    }

    private fun releaseSlot(page: Page, slot: Int) {
        val bit = 1L shl slot
        if (page.retained and bit == 0L) return
        if (objectColumns) {
            checkNotNull(page.propagators)[slot] = null
            checkNotNull(page.payloads)[slot] = null
        }
        page.retained = page.retained and bit.inv()
        if (page.retained == 0L) pages[page.index] = null
    }

    fun move(source: Int, target: Int): Long {
        if (source == target) return 1L
        var work = columns * 2L + if (objectColumns) 12L else 8L
        val from = checkNotNull(pageAt(source ushr PAGE_SHIFT))
        val sourceSlot = source and PAGE_MASK
        check(from.retained and (1L shl sourceSlot) != 0L)
        val targetSlot = target and PAGE_MASK
        val to = pageFor(target ushr PAGE_SHIFT, targetSlot + 1) { work += it }
        from.values.copyInto(to.values, targetSlot * stride, sourceSlot * stride, (sourceSlot + 1) * stride)
        if (objectColumns) {
            checkNotNull(to.propagators)[targetSlot] = checkNotNull(from.propagators)[sourceSlot]
            checkNotNull(to.payloads)[targetSlot] = checkNotNull(from.payloads)[sourceSlot]
        }
        to.retained = to.retained or (1L shl targetSlot)
        return work
    }

    fun truncateTo(count: Int): Long {
        require(count in 0..size)
        val retained = ((count.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
        var work = 4L
        if (count and PAGE_MASK != 0) pageAt(retained - 1)?.let { last ->
            val required = count and PAGE_MASK
            val keepMask = (-1L) ushr (PAGE_SIZE - required)
            last.retained = last.retained and keepMask
            last.pending = last.pending and keepMask
            if (last.retained == 0L) {
                pages[retained - 1] = null
            } else {
                resize(last, required)
                work += required * rowWork * 2L
            }
            work += 8L
        }
        for (index in retained until pages.size) {
            pages[index]?.pending = 0L
            pages[index] = null
            work++
        }
        if (retained < pages.size) {
            pages = pages.copyOf(maxOf(1, retained))
            work += pages.size * 2L
        }
        var pending = retiredHead
        retiredHead = null
        retiredTail = null
        while (pending != null) {
            val next = pending.nextRetired
            pending.nextRetired = null
            if (pending.pending != 0L) {
                if (retiredTail == null) retiredHead = pending else checkNotNull(retiredTail).nextRetired = pending
                retiredTail = pending
            }
            work += 8L
            pending = next
        }
        size = count
        return work
    }

    fun prepareRemap(active: ReclamationPreparation) {
        val rowPages = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).coerceAtLeast(1L)
        val reservedSlots = if (size == 0) {
            1L
        } else {
            val fullPages = (size ushr PAGE_SHIFT).toLong()
            val rem = size and PAGE_MASK
            val tailSlots = when {
                rem == 0 -> 0L
                fullPages > 0L -> PAGE_SIZE.toLong()
                else -> pageCapacityFor(rem).toLong()
            }
            fullPages * PAGE_SIZE + tailSlots
        }
        val reservedBytes = reservedSlots * rowBytes + rowPages * 12L
        val tableBytes = pages.size.toLong() * Long.SIZE_BYTES
        if (objectColumns) active.atomic(
            size * 4L + pages.size * 2L,
            (reservedBytes + reservedSlots * Long.SIZE_BYTES * 2L) * 4L + tableBytes,
        ) else active.atomic(
            size * (columns * 2L + 12L) + reservedBytes / Int.SIZE_BYTES * 2L + pages.size * 8L,
            reservedBytes * 4L + tableBytes,
        )
    }

    private companion object {
        const val PAGE_SHIFT = 6
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
        const val ADMISSION_INTS = 2
    }
}

// Compact grow-on-demand per-slot bitset used to mirror retired slots or dirty watch lists without touching row pages.
internal class SlotBitSet {
    private var words: LongArray = emptyLongArray()

    val wordCount: Long get() = words.size.toLong()

    operator fun get(index: Int): Boolean {
        val word = index ushr 6
        return word < words.size && (words[word] and (1L shl index)) != 0L
    }

    fun set(index: Int) {
        val word = index ushr 6
        if (word >= words.size) words = words.copyOf(maxOf(word + 1, words.size * 2))
        words[word] = words[word] or (1L shl index)
    }

    fun clear(index: Int) {
        val word = index ushr 6
        if (word < words.size) words[word] = words[word] and (1L shl index).inv()
    }

    fun ensureBitCapacity(bitCount: Int) {
        val needed = (bitCount + 63) ushr 6
        if (needed > words.size) words = words.copyOf(needed)
    }

    fun reset() {
        words = emptyLongArray()
    }
}

// During budgeted compaction a queue holds a live prefix and an unread suffix; a concurrent drain skips the gap
// and can consume either part before the next maintenance window.
internal class QueueSweep {
    var read = 0
    var write = 0

    fun reset() {
        read = 0
        write = 0
    }

    fun next(index: Int): Int = if (index >= write && index < read) read else index

    inline fun compact(ids: IntArrayList, head: Int, budget: ReclamationPreparation, keep: (Int) -> Boolean) {
        read = maxOf(read, head)
        write = maxOf(write, head)
        while (read < ids.size) {
            budget.fund(1L)
            val id = ids[read++]
            if (keep(id)) ids[write++] = id
        }
        ids.truncateTo(write)
        reset()
    }
}

// FIFO queue of clause ids or factor handles awaiting attachment or recheck, with O(1) head advancement,
// in-place retired compaction, compaction remapping, and optional budgeted incremental sweeping.
internal class LearnedClauseQueue {
    val ids = IntArrayList()
    var head = 0
    val sweep = QueueSweep()

    val pendingCount: Int get() = ids.size - head
    val isEmpty: Boolean get() = head >= ids.size
    val isNotEmpty: Boolean get() = head < ids.size

    fun add(id: Int) {
        ids.add(id)
    }

    fun clear() {
        ids.clear()
        head = 0
        sweep.reset()
    }

    fun trim() {
        ids.trim()
    }

    inline fun forEachPending(visit: () -> Unit = {}, action: (Int) -> Unit) {
        for (i in head until ids.size) {
            visit()
            action(ids[i])
        }
    }

    inline fun compactRetired(charge: () -> Unit = {}, isRetired: (Int) -> Boolean) {
        var kept = 0
        for (i in head until ids.size) {
            charge()
            val item = ids[i]
            if (!isRetired(item)) ids[kept++] = item
        }
        ids.truncateTo(kept)
        head = 0
        sweep.reset()
    }

    inline fun remap(
        remap: IntArray,
        baseOffset: Int = 0,
        charge: () -> Unit = {},
        keepRemapped: (Int) -> Boolean = { true },
    ) {
        var kept = 0
        for (i in head until ids.size) {
            charge()
            val oldIndex = ids[i] - baseOffset
            val next = remap[oldIndex]
            if (next >= 0 && keepRemapped(next)) ids[kept++] = baseOffset + next
        }
        ids.truncateTo(kept)
        head = 0
        sweep.reset()
    }

    inline fun sweep(budget: ReclamationPreparation, keep: (Int) -> Boolean) {
        sweep.compact(ids, head, budget, keep)
    }
}

// Recheck queue paired with LearnedPolicyRows stage bits for out-of-order (mismatched-level) learned pins
// and root-retracted clauses.
internal class LearnedRecheckQueue {
    val queue = LearnedClauseQueue()
    var mismatchedLevelPins = 0

    val ids: IntArrayList get() = queue.ids
    var head: Int
        get() = queue.head
        set(value) {
            queue.head = value
        }
    val pendingCount: Int get() = queue.pendingCount
    val isEmpty: Boolean get() = queue.isEmpty
    val isNotEmpty: Boolean get() = queue.isNotEmpty

    fun enqueue(rows: LearnedPolicyRows, index: Int, item: Int = index): Boolean {
        if (rows.hasStage(index, LearnedRowStage.RECHECK_QUEUED)) return false
        rows.addStage(index, LearnedRowStage.RECHECK_QUEUED)
        queue.add(item)
        return true
    }

    fun clearQueued(rows: LearnedPolicyRows, index: Int) {
        rows.clearStage(index, LearnedRowStage.RECHECK_QUEUED)
    }

    fun markMismatchedLevelPin(rows: LearnedPolicyRows, index: Int) {
        if (!rows.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) {
            rows.addStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
            mismatchedLevelPins++
        }
    }

    fun onRetire(rows: LearnedPolicyRows, index: Int) {
        if (rows.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) {
            mismatchedLevelPins--
            rows.clearStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
        }
    }

    // Standard 2WL pins carry both watched literals at the same decision level, so retracting the forced
    // literal retracts its false watch too. Only an out-of-order learned assertion whose false watch sat
    // strictly shallower can survive retraction as an unqueued unit.
    fun onUndo(
        rows: LearnedPolicyRows,
        index: Int,
        item: Int = index,
        canEnqueue: Boolean = true,
        skipStageMask: Int = LearnedRowStage.RECHECK_QUEUED,
    ): Boolean {
        if (mismatchedLevelPins == 0) return false
        if (!rows.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) return false
        mismatchedLevelPins--
        rows.clearStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
        if (!canEnqueue || rows.hasStage(index, skipStageMask)) return false
        rows.addStage(index, LearnedRowStage.RECHECK_QUEUED)
        queue.add(item)
        return true
    }

    fun clear() {
        queue.clear()
    }
}

internal inline fun IntArrayList.compactRetiredIds(charge: () -> Unit = {}, isRetired: (Int) -> Boolean) {
    var kept = 0
    for (i in 0 until size) {
        charge()
        val id = this[i]
        if (!isRetired(id)) this[kept++] = id
    }
    truncateTo(kept)
}

internal inline fun IntArrayList.remapIds(
    remap: IntArray,
    baseOffset: Int = 0,
    charge: () -> Unit = {},
    keepRemapped: (Int) -> Boolean = { true },
) {
    var kept = 0
    for (i in 0 until size) {
        charge()
        val next = remap[this[i] - baseOffset]
        if (next >= 0 && keepRemapped(next)) this[kept++] = baseOffset + next
    }
    truncateTo(kept)
}
