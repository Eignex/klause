package com.eignex.klause.solver.search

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
    private class Page(val index: Int, capacity: Int, columns: Int, objectColumns: Boolean) {
        var values = IntArray(capacity * columns)
        var admissions = LongArray(capacity)
        var propagators: Array<Any?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var payloads: Array<Any?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var retained = 0
        var pending = 0
        var nextRetired: Page? = null
        val bytes: Long get() = values.size.toLong() * Int.SIZE_BYTES + admissions.size.toLong() * Long.SIZE_BYTES
        val capacity: Int get() = admissions.size
    }

    private var pages: Array<Page?> =
        arrayOf(if (reserve) Page(0, LEARNED_POLICY_INITIAL_ROWS, columns, objectColumns) else null)
    private var retiredHead: Page? = null
    private var retiredTail: Page? = null
    var size = 0
        private set
    private val rowBytes: Long get() = columns.toLong() * Int.SIZE_BYTES + Long.SIZE_BYTES
    private val rowWork: Long get() = rowBytes / Int.SIZE_BYTES + if (objectColumns) 2L else 0L
    val preparationWork: Long get() = LEARNED_POLICY_INITIAL_ROWS * rowWork * 2L + 16L
    val hasEmptyReservation: Boolean get() = size == 0 && pages[0] != null
    val hasRetiredRows: Boolean get() = retiredHead != null

    private fun pageAt(index: Int): Page? {
        val table = pages
        return if (index < table.size) table[index] else null
    }

    private fun tableWork(index: Int): Long = if (index < pages.size) 0L else maxOf(index + 1, pages.size * 2) * 2L

    private fun allocationWork(page: Page?, required: Int): Long = when {
        page == null -> pageCapacityFor(required) * rowWork * 2L + 8L
        required > page.capacity -> pageCapacityFor(required) * rowWork * 2L + page.bytes / Int.SIZE_BYTES +
            (if (objectColumns) page.capacity * 2L else 0L) + 8L
        else -> 0L
    }

    val admissionWork: Long
        get() {
            val index = size ushr PAGE_SHIFT
            return (if (objectColumns) 9L else 7L) + tableWork(index) +
                allocationWork(pageAt(index), (size and PAGE_MASK) + 1)
        }

    // Match the dense columns' reservation only within the page that receives this row.
    private fun appendSlots(capacityHint: Int): Int =
        (capacityHint - (size and PAGE_MASK.inv())).coerceIn((size and PAGE_MASK) + 1, PAGE_SIZE)

    // The next admission's growth at one unit a row slot or table entry, 0 when its page has room.
    fun growthWork(capacityHint: Int): Long {
        val index = size ushr PAGE_SHIFT
        val held = pageAt(index)?.capacity ?: 0
        val required = appendSlots(capacityHint)
        return tableWork(index) + if (required <= held) 0 else held + pageCapacityFor(required)
    }

    private fun pageFor(index: Int, required: Int, allocated: (Long) -> Unit): Page {
        val page = pageAt(index)
        allocated(tableWork(index) + allocationWork(page, required))
        if (page == null) {
            val created = Page(index, pageCapacityFor(required), columns, objectColumns)
            if (index >= pages.size) pages = pages.copyOf(maxOf(index + 1, pages.size * 2))
            pages[index] = created
            return created
        }
        if (required > page.capacity) resize(page, pageCapacityFor(required))
        return page
    }

    private fun resize(page: Page, capacity: Int) {
        page.values = page.values.copyOf(capacity * columns)
        page.admissions = page.admissions.copyOf(capacity)
        if (objectColumns) {
            page.propagators = checkNotNull(page.propagators).copyOf(capacity)
            page.payloads = checkNotNull(page.payloads).copyOf(capacity)
        }
    }

    operator fun get(index: Int, column: Int): Int {
        val page = pageAt(index ushr PAGE_SHIFT)
        val slot = index and PAGE_MASK
        if (page == null || page.retained and (1 shl slot) == 0) return when (column) {
            LearnedRowColumn.STAGES -> LearnedRowStage.RETIRED
            LearnedRowColumn.ORIGIN -> OWN_ORIGIN
            else -> 0
        }
        return page.values[slot * columns + column]
    }

    // The array holding live row `index`, with column `c` at `rowOffset(index) + c`. An admission can replace it.
    fun rowValues(index: Int): IntArray = checkNotNull(pageAt(index ushr PAGE_SHIFT)).values

    fun rowOffset(index: Int): Int = (index and PAGE_MASK) * columns

    operator fun set(index: Int, column: Int, value: Int) {
        checkNotNull(pageAt(index ushr PAGE_SHIFT)).values[(index and PAGE_MASK) * columns + column] = value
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
        if (page.retained and (1 shl slot) != 0) page.admissions[slot] else 0L
    } ?: 0L

    fun setAdmission(index: Int, value: Long) {
        checkNotNull(pageAt(index ushr PAGE_SHIFT)).admissions[index and PAGE_MASK] = value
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

    fun add(
        stage: Int,
        lbd: Int,
        permanent: Boolean,
        origin: Int,
        admission: Long,
        value: Any?,
        capacityHint: Int = 0,
    ) {
        val slot = size and PAGE_MASK
        val page = pageFor(size ushr PAGE_SHIFT, appendSlots(capacityHint)) {}
        page.retained = page.retained or (1 shl slot)
        if (stage != 0) page.values[slot * columns + LearnedRowColumn.STAGES] = stage
        page.values[slot * columns + LearnedRowColumn.LBD] = lbd
        page.values[slot * columns + LearnedRowColumn.PERMANENT] = if (permanent) 1 else 0
        page.values[slot * columns + LearnedRowColumn.TIER] = ClauseTier.UNSET.ordinal
        page.values[slot * columns + LearnedRowColumn.ORIGIN] = origin
        page.admissions[slot] = admission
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
        setAdmission(index, admission)
    }

    fun enqueueRetired(index: Int) {
        val page = checkNotNull(pageAt(index ushr PAGE_SHIFT))
        val bit = 1 shl (index and PAGE_MASK)
        check(page.pending and bit == 0)
        if (page.pending == 0) {
            if (retiredTail == null) retiredHead = page else checkNotNull(retiredTail).nextRetired = page
            retiredTail = page
        }
        page.pending = page.pending or bit
    }

    fun releaseRetired() {
        val page = checkNotNull(retiredHead)
        val slot = page.pending.countTrailingZeroBits()
        page.pending = page.pending and (1 shl slot).inv()
        releaseSlot(page, slot)
        if (page.pending == 0) {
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
            page.pending = 0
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
        check(page.pending and (1 shl (index and PAGE_MASK)) == 0)
        releaseSlot(page, index and PAGE_MASK)
    }

    private fun releaseSlot(page: Page, slot: Int) {
        if (page.retained and (1 shl slot) == 0) return
        if (objectColumns) {
            checkNotNull(page.propagators)[slot] = null
            checkNotNull(page.payloads)[slot] = null
        }
        page.retained = page.retained and (1 shl slot).inv()
        if (page.retained == 0) pages[page.index] = null
    }

    fun move(source: Int, target: Int): Long {
        if (source == target) return 1L
        var work = columns * 2L + if (objectColumns) 12L else 8L
        val from = checkNotNull(pageAt(source ushr PAGE_SHIFT))
        val sourceSlot = source and PAGE_MASK
        check(from.retained and (1 shl sourceSlot) != 0)
        val targetSlot = target and PAGE_MASK
        val to = pageFor(target ushr PAGE_SHIFT, targetSlot + 1) { work += it }
        from.values.copyInto(to.values, targetSlot * columns, sourceSlot * columns, (sourceSlot + 1) * columns)
        to.admissions[targetSlot] = from.admissions[sourceSlot]
        if (objectColumns) {
            checkNotNull(to.propagators)[targetSlot] = checkNotNull(from.propagators)[sourceSlot]
            checkNotNull(to.payloads)[targetSlot] = checkNotNull(from.payloads)[sourceSlot]
        }
        to.retained = to.retained or (1 shl targetSlot)
        return work
    }

    fun truncateTo(count: Int): Long {
        require(count in 0..size)
        val retained = ((count.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
        var work = 4L
        if (count and PAGE_MASK != 0) pageAt(retained - 1)?.let { last ->
            val required = count and PAGE_MASK
            last.retained = last.retained and ((1 shl required) - 1)
            last.pending = last.pending and ((1 shl required) - 1)
            if (last.retained == 0) {
                pages[retained - 1] = null
            } else {
                resize(last, required)
                work += required * rowWork * 2L
            }
            work += 8L
        }
        for (index in retained until pages.size) {
            pages[index]?.pending = 0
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
            if (pending.pending != 0) {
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
        val pageBytes = PAGE_SIZE * rowBytes + 12L
        val tableBytes = pages.size.toLong() * Long.SIZE_BYTES
        if (objectColumns) active.atomic(size * 4L + pages.size * 2L,
            rowPages * (pageBytes + PAGE_SIZE * Long.SIZE_BYTES * 2L) * 4L + tableBytes)
        else active.atomic(size * (columns * 2L + 12L) + rowPages * pageBytes / Int.SIZE_BYTES * 2L +
            pages.size * 8L, rowPages * pageBytes * 4L + tableBytes)
    }

    private companion object {
        const val PAGE_SHIFT = 4
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
