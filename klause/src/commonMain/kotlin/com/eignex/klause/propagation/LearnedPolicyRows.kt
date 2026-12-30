package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.MutableIntObjectIndex
import com.eignex.util.arrays.emptyIntArray

internal open class LearnedPolicyRows(
    private val columns: Int,
    private val objectColumns: Boolean,
    reserve: Boolean = true,
) {
    private class Page(capacity: Int, columns: Int, objectColumns: Boolean) : DirectoryPage<Page>() {
        var values = IntArray(capacity * columns)
        var admissions = LongArray(capacity)
        var propagators: Array<LearnedPropagator?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var payloads: Array<Any?>? = if (objectColumns) arrayOfNulls(capacity) else null
        var retained = 0
        var pending = 0
        var nextRetired: Page? = null
        override val occupied: Boolean get() = retained != 0
        val bytes: Long get() = values.size.toLong() * Int.SIZE_BYTES + admissions.size.toLong() * Long.SIZE_BYTES
        val capacity: Int get() = admissions.size
    }

    private val directory = MutableIntObjectIndex<Page>()
    private var primary: Page? =
        if (reserve) Page(LEARNED_POLICY_INITIAL_ROWS, columns, objectColumns) else null

    // Every installed page after the first is reachable by its index, so a read never walks the directory.
    // Preparation reserves the first chunk, but a store using only the primary page can share the empty
    // chunk. Later chunks exist only while one of their pages does.
    private val chunkShift = if (objectColumns) GENERAL_CHUNK_SHIFT else NATIVE_CHUNK_SHIFT
    private val chunkSize = 1 shl chunkShift
    private val emptyChunk = if (objectColumns) GENERAL_EMPTY_CHUNK else NATIVE_EMPTY_CHUNK
    private var chunks: Array<Array<Page?>> = arrayOf(emptyChunk)
    private var chunkPages = IntArray(1)
    private var retiredHead: Page? = null
    private var retiredTail: Page? = null

    // Chunk c > 0 needs 2^ceil(log2(c)) slots after the first chunk. Each nonempty size class sets
    // one bit, so even sparse removals find the smallest sufficient directory without probing its tail.
    private val chunksByOrder = IntArray(Int.SIZE_BITS - PAGE_SHIFT - chunkShift + 1)
    private var occupiedOrders = 0
    private val emptied = EmptyPages(::unlink, ::directoryRemovalWork)
    var size = 0
        private set
    private val rowBytes: Long get() = columns.toLong() * Int.SIZE_BYTES + Long.SIZE_BYTES
    private val rowWork: Long get() = rowBytes / Int.SIZE_BYTES + if (objectColumns) 2L else 0L
    val preparationWork: Long
        get() = LEARNED_POLICY_INITIAL_ROWS * rowWork * 2L + chunkSize * 2L + chunksByOrder.size + 80L
    val hasEmptyReservation: Boolean get() = size == 0 && primary?.capacity?.let { it > 0 } == true
    val hasRetiredRows: Boolean get() = retiredHead != null

    private fun pageAt(index: Int): Page? {
        if (index == 0) return primary
        val table = chunks
        val chunk = index ushr chunkShift
        return if (chunk < table.size) table[chunk][index and (chunkSize - 1)] else null
    }

    private fun chunkOrder(chunk: Int): Int = Int.SIZE_BITS - (chunk - 1).countLeadingZeroBits()

    private fun chunkCapacity(chunk: Int): Int = if (chunk == 0) 1 else (1 shl chunkOrder(chunk)) + 1

    private fun directoryRemovalWork(index: Int): Long {
        val chunk = index ushr chunkShift
        return if (chunk != 0 && chunkPages[chunk] == 1) CHUNK_ORDER_WORK else 0L
    }

    private fun tableInstallWork(index: Int): Long {
        val chunk = index ushr chunkShift
        if (chunk == 0) return 0L
        // Growth prepays the copy that trims the chunk directory after its last chunks empty.
        val directoryWork = if (chunk < chunks.size) 0L else chunkCapacity(chunk) * 4L
        val chunkWork =
            if (chunk < chunks.size && chunks[chunk] !== emptyChunk) 0L else chunkSize * 2L + CHUNK_ORDER_WORK
        return directoryWork + chunkWork
    }

    private fun installInTable(index: Int, page: Page) {
        val chunk = index ushr chunkShift
        if (chunk >= chunks.size) {
            val capacity = chunkCapacity(chunk)
            val previous = chunks
            chunks = Array(capacity) { if (it < previous.size) previous[it] else emptyChunk }
            chunkPages = chunkPages.copyOf(capacity)
        }
        if (chunks[chunk] === emptyChunk) {
            chunks[chunk] = arrayOfNulls(chunkSize)
            if (chunk != 0) {
                val order = chunkOrder(chunk)
                chunksByOrder[order]++
                occupiedOrders = occupiedOrders or (1 shl order)
            }
        }
        chunks[chunk][index and (chunkSize - 1)] = page
        chunkPages[chunk]++
    }

    private fun removeFromTable(index: Int) {
        val chunk = index ushr chunkShift
        chunks[chunk][index and (chunkSize - 1)] = null
        if (--chunkPages[chunk] > 0 || chunk == 0) return
        chunks[chunk] = emptyChunk
        val order = chunkOrder(chunk)
        if (--chunksByOrder[order] != 0) return
        occupiedOrders = occupiedOrders and (1 shl order).inv()
        val capacity = occupiedOrders.takeHighestOneBit() + 1
        if (capacity < chunks.size) {
            val previous = chunks
            chunks = Array(capacity) { previous[it] }
            chunkPages = chunkPages.copyOf(capacity)
        }
    }

    private fun allocationWork(page: Page?, required: Int): Long = when {
        page == null -> pageCapacityFor(required) * rowWork * 2L + 8L
        required > page.capacity -> pageCapacityFor(required) * rowWork * 2L + page.bytes / Int.SIZE_BYTES +
            (if (objectColumns) page.capacity * 2L else 0L) + 8L
        else -> 0L
    }

    val admissionWork: Long
        get() {
            val index = size ushr PAGE_SHIFT
            val page = pageAt(index)
            val insertion =
                if (index == 0 || page != null) 0L else tableInstallWork(index) + directory.insertionWork(index)
            return (if (objectColumns) 9L else 7L) + insertion + allocationWork(page, (size and PAGE_MASK) + 1)
        }

    private fun pageFor(index: Int, required: Int, allocated: (Long) -> Unit): Page {
        val page = pageAt(index)
        allocated(allocationWork(page, required))
        if (page == null) {
            val created = Page(pageCapacityFor(required), columns, objectColumns)
            if (index == 0) primary = created else {
                created.slot = directory.getOrPutSlot(index) { created }
                allocated(directory.lastWork + tableInstallWork(index))
                installInTable(index, created)
            }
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

    fun admission(index: Int): Long = pageAt(index ushr PAGE_SHIFT)?.let { page ->
        val slot = index and PAGE_MASK
        if (page.retained and (1 shl slot) != 0) page.admissions[slot] else 0L
    } ?: 0L

    fun propagator(index: Int): LearnedPropagator? = pageAt(index ushr PAGE_SHIFT)?.propagators
        ?.getOrNull(index and PAGE_MASK)

    fun setPropagator(index: Int, value: LearnedPropagator) {
        checkNotNull(checkNotNull(pageAt(index ushr PAGE_SHIFT)).propagators)[index and PAGE_MASK] =
            value.takeUnless { it === RetiredLearnedPropagator }
    }

    fun payload(index: Int): Any? = pageAt(index ushr PAGE_SHIFT)?.payloads?.getOrNull(index and PAGE_MASK)

    fun setPayload(index: Int, value: Any?): Any? {
        val values = checkNotNull(checkNotNull(pageAt(index ushr PAGE_SHIFT)).payloads)
        val slot = index and PAGE_MASK
        val old = values[slot]
        values[slot] = value
        return old
    }

    fun add(stage: Int, lbd: Int, permanent: Boolean, origin: Int, admission: Long, value: LearnedPropagator?) {
        val slot = size and PAGE_MASK
        val page = pageFor(size ushr PAGE_SHIFT, slot + 1) {}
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
        fun clear(page: Page) {
            page.pending = 0
            page.nextRetired = null
            work += 2L
        }
        primary?.let(::clear)
        directory.forEach({ work += it }) { _, page -> clear(page) }
        retiredHead = null
        retiredTail = null
        return work
    }

    fun releaseEmptyReservation() {
        check(size == 0)
        primary?.let(::discard)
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
        if (page.retained == 0) discard(page)
    }

    private fun discard(page: Page) {
        if (page.capacity == 0) return
        page.values = emptyIntArray()
        page.admissions = longArrayOf()
        if (objectColumns) {
            page.propagators = emptyArray()
            page.payloads = emptyArray()
        }
        page.retained = 0
        page.pending = 0
        emptied.add(page)
    }

    fun sweepDirectory(active: ReclamationPreparation) = emptied.drain({
        active.fund(it)
    }, active::advanced)

    private fun unlink(page: Page) {
        val slot = page.slot
        if (slot == null) {
            check(primary === page)
            primary = null
        } else {
            check(directory.remove(slot, {}, {}))
            removeFromTable(slot.key)
        }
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
        var work = 4L
        val retained = ((count.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt()
        if (count == 0) primary?.let {
            discard(it)
            work += 8L
        }
        if (count > 0 && count and PAGE_MASK != 0) {
            val last = pageAt((count - 1) ushr PAGE_SHIFT)
            if (last != null) {
                val required = count and PAGE_MASK
                last.retained = last.retained and ((1 shl required) - 1)
                last.pending = last.pending and ((1 shl required) - 1)
                if (last.retained == 0) {
                    discard(last)
                    work += 8L
                } else {
                    resize(last, required)
                    work += required * rowWork * 2L + 8L
                }
            }
        }
        directory.forEach({ work += it }) { index, page ->
            if (index >= retained) {
                discard(page)
                work += 8L
            }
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
        emptied.drain({ work += it })
        size = count
        return work
    }

    fun prepareRemap(active: ReclamationPreparation) {
        val pages = ((size.toLong() + PAGE_MASK) ushr PAGE_SHIFT).coerceAtLeast(1L)
        val pageBytes = PAGE_SIZE * rowBytes + 12L
        if (objectColumns) active.atomic(size * 4L + (directory.size + 1L) * 2L,
            pages * (pageBytes + PAGE_SIZE * Long.SIZE_BYTES * 2L) * 4L + (directory.size + 1L) * Long.SIZE_BYTES)
        else active.atomic(size * (columns * 2L + 12L) + pages * pageBytes / Int.SIZE_BYTES * 2L +
            (directory.size + 1L) * 8L, pages * pageBytes * 4L + (directory.size + 1L) * Long.SIZE_BYTES)
    }

    private companion object {
        // Compute the size class, update its count and mask, and read the highest occupied bit.
        const val CHUNK_ORDER_WORK = 4L
        const val GENERAL_CHUNK_SHIFT = 7
        const val NATIVE_CHUNK_SHIFT = 11
        val GENERAL_EMPTY_CHUNK = arrayOfNulls<Page>(1 shl GENERAL_CHUNK_SHIFT)
        val NATIVE_EMPTY_CHUNK = arrayOfNulls<Page>(1 shl NATIVE_CHUNK_SHIFT)
        const val PAGE_SHIFT = 4
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
