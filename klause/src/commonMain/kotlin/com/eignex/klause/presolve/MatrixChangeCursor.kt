package com.eignex.klause.presolve

import com.eignex.klause.util.GenerationMarks
import com.eignex.util.collections.IntArrayList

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
    val hasVisitedBoolCols: Boolean get() = boolColPos >= 0
    val hasVisitedIntCols: Boolean get() = intColPos >= 0
    val hasVisitedRealCols: Boolean get() = realColPos >= 0

    fun reset() {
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

    private val slotMarks = GenerationMarks(16)
    private val colMarks = GenerationMarks(maxOf(numBoolVars, numIntVars, numRealVars))

    val slotLogSize: Int get() = slotLog.size
    val boolColLogSize: Int get() = boolColLog.size
    val intColLogSize: Int get() = intColLog.size
    val realColLogSize: Int get() = realColLog.size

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

    fun truncate(slotSize: Int, boolSize: Int, intSize: Int, realSize: Int) {
        slotLog.truncateTo(slotSize)
        boolColLog.truncateTo(boolSize)
        intColLog.truncateTo(intSize)
        realColLog.truncateTo(realSize)
    }

    fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        numBoolVars = newCount
        colMarks.ensureCapacity(newCount)
    }

    fun shrinkBoolVars(targetCount: Int) {
        if (targetCount >= numBoolVars) return
        numBoolVars = targetCount
    }

    fun syncToHead(cursor: MatrixChangeCursor) {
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

    fun drainSlots(cursor: MatrixChangeCursor, slotCount: Int, include: (Int) -> Boolean): IntArray =
        drainSlotLog(cursor, slotCount, include, include)

    fun drainSlotIds(cursor: MatrixChangeCursor, slotCount: Int, includeOnFirstVisit: (Int) -> Boolean): IntArray =
        drainSlotLog(cursor, slotCount, includeOnFirstVisit) { true }

    private inline fun drainSlotLog(
        cursor: MatrixChangeCursor,
        slotCount: Int,
        includeOnFirstVisit: (Int) -> Boolean,
        includeChanged: (Int) -> Boolean,
    ): IntArray {
        val head = slotLog.size
        if (cursor.slotPos < 0) {
            val out = IntArrayList(slotCount)
            for (slot in 0 until slotCount) {
                if (includeOnFirstVisit(slot)) out.add(slot)
            }
            cursor.slotPos = head
            return out.toIntArray()
        }
        val start = cursor.slotPos
        if (start >= head) return EMPTY_INT_ARRAY
        slotMarks.ensureCapacity(slotCount)
        slotMarks.clear()
        val out = IntArrayList(head - start)
        for (i in start until head) {
            val slot = slotLog[i]
            if (slot < slotCount && slot !in slotMarks && includeChanged(slot)) {
                slotMarks.add(slot)
                out.add(slot)
            }
        }
        cursor.slotPos = head
        return out.toIntArray()
    }

    fun drainBoolCols(cursor: MatrixChangeCursor): IntArray =
        drainCols(boolColLog, cursor.boolColPos, numBoolVars).also { cursor.boolColPos = boolColLog.size }

    fun drainIntCols(cursor: MatrixChangeCursor): IntArray =
        drainCols(intColLog, cursor.intColPos, numIntVars).also { cursor.intColPos = intColLog.size }

    fun drainRealCols(cursor: MatrixChangeCursor): IntArray =
        drainCols(realColLog, cursor.realColPos, numRealVars).also { cursor.realColPos = realColLog.size }

    private fun drainCols(log: IntArrayList, start: Int, columnCount: Int): IntArray {
        if (start < 0) return IntArray(columnCount) { it }
        val head = log.size
        if (start >= head) return EMPTY_INT_ARRAY
        colMarks.clear()
        val out = IntArrayList(head - start)
        for (i in start until head) {
            val col = log[i]
            if (colMarks.add(col)) out.add(col)
        }
        return out.toIntArray()
    }

    companion object {
        private val EMPTY_INT_ARRAY = IntArray(0)
    }
}
