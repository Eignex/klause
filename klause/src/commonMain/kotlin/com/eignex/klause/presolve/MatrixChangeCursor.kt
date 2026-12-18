package com.eignex.klause.presolve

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

    private var slotStamp = IntArray(16)
    private var slotStampGen = 0
    private var colStamp = IntArray(maxOf(numBoolVars, numIntVars, numRealVars))
    private var colStampGen = 0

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
        if (colStamp.size < newCount) {
            colStamp = IntArray(maxOf(newCount, colStamp.size * 2))
            colStampGen = 0
        }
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

    fun drainSlots(
        cursor: MatrixChangeCursor,
        slotCount: Int,
        include: (Int) -> Boolean,
    ): IntArray {
        val head = slotLog.size
        if (cursor.slotPos < 0) {
            val out = IntArrayList(slotCount)
            for (slot in 0 until slotCount) {
                if (include(slot)) out.add(slot)
            }
            cursor.slotPos = head
            return out.toIntArray()
        }
        val start = cursor.slotPos
        if (start >= head) return EMPTY_INT_ARRAY
        val stamp = nextSlotStamp(slotCount)
        val out = IntArrayList(head - start)
        for (i in start until head) {
            val slot = slotLog[i]
            if (slot < slotCount && slotStamp[slot] != stamp && include(slot)) {
                slotStamp[slot] = stamp
                out.add(slot)
            }
        }
        cursor.slotPos = head
        return out.toIntArray()
    }

    fun drainSlotIds(
        cursor: MatrixChangeCursor,
        slotCount: Int,
        includeOnFirstVisit: (Int) -> Boolean,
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
        val stamp = nextSlotStamp(slotCount)
        val out = IntArrayList(head - start)
        for (i in start until head) {
            val slot = slotLog[i]
            if (slot < slotCount && slotStamp[slot] != stamp) {
                slotStamp[slot] = stamp
                out.add(slot)
            }
        }
        cursor.slotPos = head
        return out.toIntArray()
    }

    fun drainBoolCols(cursor: MatrixChangeCursor): IntArray {
        val head = boolColLog.size
        if (cursor.boolColPos < 0) {
            cursor.boolColPos = head
            return IntArray(numBoolVars) { it }
        }
        return drainCols(boolColLog, cursor.boolColPos, head).also { cursor.boolColPos = head }
    }

    fun drainIntCols(cursor: MatrixChangeCursor): IntArray {
        val head = intColLog.size
        if (cursor.intColPos < 0) {
            cursor.intColPos = head
            return IntArray(numIntVars) { it }
        }
        return drainCols(intColLog, cursor.intColPos, head).also { cursor.intColPos = head }
    }

    fun drainRealCols(cursor: MatrixChangeCursor): IntArray {
        val head = realColLog.size
        if (cursor.realColPos < 0) {
            cursor.realColPos = head
            return IntArray(numRealVars) { it }
        }
        return drainCols(realColLog, cursor.realColPos, head).also { cursor.realColPos = head }
    }

    private fun drainCols(log: IntArrayList, start: Int, head: Int): IntArray {
        if (start >= head) return EMPTY_INT_ARRAY
        val stamp = nextColStamp()
        val out = IntArrayList(head - start)
        for (i in start until head) {
            val col = log[i]
            if (colStamp[col] != stamp) {
                colStamp[col] = stamp
                out.add(col)
            }
        }
        return out.toIntArray()
    }

    private fun nextSlotStamp(slotCount: Int): Int {
        if (slotStamp.size < slotCount) {
            slotStamp = IntArray(maxOf(slotCount, slotStamp.size * 2))
            slotStampGen = 0
        }
        var next = slotStampGen + 1
        if (next == Int.MAX_VALUE) {
            slotStamp.fill(0)
            next = 1
        }
        slotStampGen = next
        return next
    }

    private fun nextColStamp(): Int {
        var next = colStampGen + 1
        if (next == Int.MAX_VALUE) {
            colStamp.fill(0)
            next = 1
        }
        colStampGen = next
        return next
    }

    companion object {
        private val EMPTY_INT_ARRAY = IntArray(0)
    }
}
