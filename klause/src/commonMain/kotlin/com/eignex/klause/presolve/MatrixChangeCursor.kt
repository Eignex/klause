package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Per-pass read positions into a PresolveMatrix's append-only change logs.
// A negative position (-1) indicates the pass has not visited that stream yet, so the first drain
// scans all live entries; later drains yield only deduplicated live entries modified since the cursor.
internal class MatrixChangeCursor internal constructor(
    internal var slotPos: Int = -1,
    internal var boolColPos: Int = -1,
    internal var intColPos: Int = -1,
    internal var realColPos: Int = -1,
) {
    val hasVisitedSlots: Boolean get() = slotPos >= 0

    // A pass can restore its published positions after a later stream stops. Keep the paid prefix
    // on the reader that scanned it. A snapshot never borrows another reader's mutable buffers.
    internal var slots: ChangeDrain? = null
    internal var bools: ChangeDrain? = null
    internal var ints: ChangeDrain? = null
    internal var reals: ChangeDrain? = null

    internal fun discardDrains() {
        slots = null
        bools = null
        ints = null
        reals = null
    }

    fun reset() {
        discardDrains()
        slotPos = -1
        boolColPos = -1
        intColPos = -1
        realColPos = -1
    }

    fun copy(): MatrixChangeCursor = MatrixChangeCursor(slotPos, boolColPos, intColPos, realColPos)

    fun restoreFrom(saved: MatrixChangeCursor) {
        slotPos = saved.slotPos
        boolColPos = saved.boolColPos
        intColPos = saved.intColPos
        realColPos = saved.realColPos
    }
}

// The first visit enumerates ids directly. Later visits deduplicate log entries across grants.
internal class ChangeDrain(
    val log: IntArrayList,
    val start: Int,
    val revision: Long,
    val tombstones: Int,
) {
    private val seen = if (start < 0) null else IntHashSet()
    private var ids: IntArrayList? = null
    private var next = maxOf(0, start)

    fun read(count: Int, control: ExecutionControl, live: PresolveMatrix?): IntArray? {
        val end = if (start < 0) count else log.size
        val scan = control as? PresolveScan ?: PresolveScan(control)
        if (scan.poll()) return null
        val available = scan.admission?.quotaAvailable ?: scan.presolveBudget()?.remaining() ?: Long.MAX_VALUE
        val limit = next + minOf(available, (end - next).toLong()).toInt()
        // The first enumeration has a known result size. A delta can consist entirely of one repeated id.
        val capacity = if (start < 0) minOf(limit, live?.liveSlotCount ?: count) else 0
        val output = ids ?: IntArrayList(capacity).also { ids = it }
        while (next < limit) {
            if (scan.poll()) return null
            val id = if (start < 0) next else log[next]
            if (id < count && (seen == null || seen.add(id)) && (live == null || live.isLive(id))) output.add(id)
            next++
            scan.charge(1L)
        }
        if (scan.presolveStoppedImmediately() || next < end) return null
        return output.toIntArray()
    }
}

// Append-only change logs for slots and columns, read incrementally via per-pass MatrixChangeCursors.
internal class MatrixChangeLog(
    private var numBoolVars: Int,
    private val numIntVars: Int,
    private val numRealVars: Int,
) {
    private val slotLog = IntArrayList(0)
    private val boolColLog = IntArrayList(0)
    private val intColLog = IntArrayList(0)
    private val realColLog = IntArrayList(0)

    private var revision = 0L

    fun copyInto(dest: MatrixChangeLog) {
        dest.slotLog.addAll(slotLog)
        dest.boolColLog.addAll(boolColLog)
        dest.intColLog.addAll(intColLog)
        dest.realColLog.addAll(realColLog)
        dest.revision = revision
    }

    fun entries(): Long = slotLog.size.toLong() + boolColLog.size + intColLog.size + realColLog.size

    val slotLogSize: Int get() = slotLog.size

    fun recordSlot(slot: Int) {
        slotLog.add(slot)
    }

    fun recordBoolCol(v: Int) {
        boolColLog.add(v)
    }

    fun recordIntCol(v: Int) {
        intColLog.add(v)
    }

    fun recordRealCol(r: Int) {
        realColLog.add(r)
    }

    // Drops every change logged after [head] was synced.
    fun truncate(head: MatrixChangeCursor) {
        // A later edit can reuse an offset occupied by a rolled-back entry.
        if (!unchangedSince(head, bools = true, ints = true, reals = true)) revision++
        slotLog.truncateTo(head.slotPos)
        boolColLog.truncateTo(head.boolColPos)
        intColLog.truncateTo(head.intColPos)
        realColLog.truncateTo(head.realColPos)
    }

    fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        numBoolVars = newCount
    }

    fun shrinkBoolVars(targetCount: Int) {
        if (targetCount >= numBoolVars) return
        // New columns participate in first visits even when no pin was logged.
        revision++
        numBoolVars = targetCount
    }

    fun syncToHead(cursor: MatrixChangeCursor) {
        cursor.discardDrains()
        cursor.slotPos = slotLog.size
        cursor.boolColPos = boolColLog.size
        cursor.intColPos = intColLog.size
        cursor.realColPos = realColLog.size
    }

    fun hasPendingSlots(cursor: MatrixChangeCursor): Boolean =
        cursor.slotPos < 0 || cursor.slotPos < slotLog.size

    fun hasPendingBoolCols(cursor: MatrixChangeCursor): Boolean =
        cursor.boolColPos < 0 || cursor.boolColPos < boolColLog.size

    fun hasPendingIntCols(cursor: MatrixChangeCursor): Boolean =
        cursor.intColPos < 0 || cursor.intColPos < intColLog.size

    fun hasPendingRealCols(cursor: MatrixChangeCursor): Boolean =
        cursor.realColPos < 0 || cursor.realColPos < realColLog.size

    // Whether `cursor` has seen every slot change and every change to the selected column kinds. A cursor that has not
    // visited one of those streams is never unchanged.
    fun unchangedSince(
        cursor: MatrixChangeCursor,
        bools: Boolean = false,
        ints: Boolean = false,
        reals: Boolean = false,
    ): Boolean = !hasPendingSlots(cursor) &&
        !(bools && hasPendingBoolCols(cursor)) &&
        !(ints && hasPendingIntCols(cursor)) &&
        !(reals && hasPendingRealCols(cursor))

    fun drainSlots(
        cursor: MatrixChangeCursor,
        matrix: PresolveMatrix,
        control: ExecutionControl,
        includeRemoved: Boolean,
    ): IntArray? {
        val live = if (includeRemoved && cursor.hasVisitedSlots) null else matrix
        return drain(slotLog, cursor.slotPos, matrix.slotCount, control, cursor.slots, live) { cursor.slots = it }
            ?.also { cursor.slotPos = slotLog.size }
    }

    fun drainBoolCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        drain(boolColLog, cursor.boolColPos, numBoolVars, control, cursor.bools) { cursor.bools = it }
            ?.also { cursor.boolColPos = boolColLog.size }

    fun drainIntCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        drain(intColLog, cursor.intColPos, numIntVars, control, cursor.ints) { cursor.ints = it }
            ?.also { cursor.intColPos = intColLog.size }

    fun drainRealCols(cursor: MatrixChangeCursor, control: ExecutionControl): IntArray? =
        drain(realColLog, cursor.realColPos, numRealVars, control, cursor.reals) { cursor.reals = it }
            ?.also { cursor.realColPos = realColLog.size }

    @Suppress("LongParameterList")
    private inline fun drain(
        log: IntArrayList,
        start: Int,
        count: Int,
        control: ExecutionControl,
        pending: ChangeDrain?,
        live: PresolveMatrix? = null,
        retain: (ChangeDrain?) -> Unit,
    ): IntArray? {
        if (start >= log.size) {
            retain(null)
            return EMPTY_INT_ARRAY
        }
        // Only a removal can change a slot's previously observed liveness between grants.
        val tombstones = if (live == null) -1 else live.slotCount - live.liveSlotCount
        val reader = pending?.takeIf {
            it.log === log && it.start == start && it.revision == revision && it.tombstones == tombstones
        } ?: ChangeDrain(log, start, revision, tombstones).also(retain)
        return reader.read(count, control, live)
    }

    companion object {
        private val EMPTY_INT_ARRAY = IntArray(0)
    }
}
