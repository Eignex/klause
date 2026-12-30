package com.eignex.klause.propagation.factor.scheduling.internals

import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Per-session scratch buffers for Diffn propagation, reused across wakes so per-box snapshots, candidate
// obstacle lists, and sweep-line segment trees avoid per-wake allocations.
internal class DiffnScratch {
    var xMin: LongArray = emptyLongArray()
        private set
    var xMax: LongArray = emptyLongArray()
        private set
    var xSize: LongArray = emptyLongArray()
        private set
    var xEnd: LongArray = emptyLongArray()
        private set
    var yMin: LongArray = emptyLongArray()
        private set
    var yMax: LongArray = emptyLongArray()
        private set
    var ySize: LongArray = emptyLongArray()
        private set
    var yEnd: LongArray = emptyLongArray()
        private set
    var canVanish: BooleanArray = emptyBooleanArray()
        private set
    var candidates: IntArray = emptyIntArray()
        private set
    var inCandidates: BooleanArray = emptyBooleanArray()
        private set

    var entries: LongArray = emptyLongArray()
        private set
    var ends: LongArray = emptyLongArray()
        private set
    var orthogonalStarts: LongArray = emptyLongArray()
        private set
    var orthogonalEnds: LongArray = emptyLongArray()
        private set

    var obstacleCount: Int = 0
    var touchesMin: Boolean = false
    var touchesMax: Boolean = false
    var sweepHasFeasible: Boolean = false
    var sweepFirst: Long = 0L
    var sweepLast: Long = 0L

    var maxXPos: Long = 0L
    var maxYPos: Long = 0L
    var maxXPair: Long = Long.MIN_VALUE
    var maxYPair: Long = Long.MIN_VALUE
    var hasNegativePairSize: Boolean = false
    var candCount: Int = 0

    private val yCoords = LongArrayList()
    private val eventX = LongArrayList()
    private val eventCode = IntArrayList()
    private var yLeft = emptyIntArray()
    private var yRight = emptyIntArray()
    private var segAdd = emptyIntArray()
    private var segMin = emptyIntArray()

    fun min(xAxis: Boolean): LongArray = if (xAxis) xMin else yMin
    fun max(xAxis: Boolean): LongArray = if (xAxis) xMax else yMax
    fun size(xAxis: Boolean): LongArray = if (xAxis) xSize else ySize
    fun end(xAxis: Boolean): LongArray = if (xAxis) xEnd else yEnd

    fun ensureBoxes(n: Int) {
        if (xMin.size >= n) return
        val cap = maxOf(n, xMin.size * 2)
        xMin = LongArray(cap)
        xMax = LongArray(cap)
        xSize = LongArray(cap)
        xEnd = LongArray(cap)
        yMin = LongArray(cap)
        yMax = LongArray(cap)
        ySize = LongArray(cap)
        yEnd = LongArray(cap)
        canVanish = BooleanArray(cap)
        candidates = IntArray(cap)
        inCandidates = BooleanArray(cap)
        entries = LongArray(cap)
        ends = LongArray(cap)
        orthogonalStarts = LongArray(cap)
        orthogonalEnds = LongArray(cap)
    }

    @Suppress("LongParameterList")
    fun feasibleColumn(
        state: PropagationState,
        m: Int,
        column: Long,
        oMin: Long,
        oMax: Long,
        order: IntArray,
    ): Boolean {
        var cursor = oMin
        for (position in 0 until m) {
            val idx = order[position]
            state.finiteWork.check()
            if (column < entries[idx] || column > ends[idx] || orthogonalEnds[idx] < cursor) continue
            if (orthogonalStarts[idx] > cursor) return true
            if (orthogonalEnds[idx] >= oMax) return false
            cursor = orthogonalEnds[idx] + 1L
        }
        return true
    }

    // O(m log m) sweep-line with a min-cover segment tree over compressed orthogonal intervals,
    // finding the earliest and latest column in `[pMin, pMax]` that leaves an uncovered orthogonal coordinate.
    @Suppress("LongParameterList")
    fun sweepFeasibleRange(
        state: PropagationState,
        pMin: Long,
        pMax: Long,
        oMin: Long,
        oMax: Long,
        m: Int,
        needLast: Boolean,
    ) {
        val yCount = compressOrthogonalCoords(oMin, oMax, m)
        val evCount = buildSweepEvents(pMin, pMax, oMin, oMax, m, yCount)
        val evOrder = state.schedulingSort(evCount).sort(evCount) { a, b ->
            eventX[a].compareTo(eventX[b])
        }
        val treeSize = maxOf(4, 4 * yCount)
        if (segAdd.size < treeSize) {
            val cap = maxOf(treeSize, segAdd.size * 2)
            segAdd = IntArray(cap)
            segMin = IntArray(cap)
        } else {
            segAdd.fill(0, 0, treeSize)
            segMin.fill(0, 0, treeSize)
        }
        var prevX = pMin
        var hasFeasible = false
        var firstFeasible = pMin
        var lastFeasible = pMax
        var idx = 0
        while (idx < evCount) {
            state.finiteWork.check()
            val ex = eventX[evOrder[idx]]
            if (ex > prevX && segMin[1] == 0) {
                if (!hasFeasible) {
                    hasFeasible = true
                    firstFeasible = prevX
                }
                if (!needLast) {
                    sweepHasFeasible = true
                    sweepFirst = firstFeasible
                    sweepLast = pMax
                    return
                }
                lastFeasible = ex - 1L
            }
            while (idx < evCount && eventX[evOrder[idx]] == ex) {
                val code = eventCode[evOrder[idx++]]
                val r = if (code >= 0) code else code.inv()
                val delta = if (code >= 0) 1 else -1
                segUpdate(1, 0, yCount - 1, yLeft[r], yRight[r], delta)
            }
            prevX = ex
        }
        if (segMin[1] == 0) {
            if (!hasFeasible) {
                hasFeasible = true
                firstFeasible = prevX
            }
            lastFeasible = pMax
        }
        sweepHasFeasible = hasFeasible
        sweepFirst = firstFeasible
        sweepLast = lastFeasible
    }

    private fun compressOrthogonalCoords(oMin: Long, oMax: Long, m: Int): Int {
        yCoords.clear()
        yCoords.add(oMin)
        for (r in 0 until m) {
            val yLo = maxOf(orthogonalStarts[r], oMin)
            val yHi = minOf(orthogonalEnds[r], oMax)
            yCoords.add(yLo)
            if (yHi < oMax) yCoords.add(yHi + 1L)
        }
        yCoords.sort()
        var yCount = 0
        for (k in 0 until yCoords.size) {
            val v = yCoords[k]
            if (yCount == 0 || yCoords[yCount - 1] != v) yCoords[yCount++] = v
        }
        return yCount
    }

    @Suppress("LongParameterList")
    private fun buildSweepEvents(
        pMin: Long,
        pMax: Long,
        oMin: Long,
        oMax: Long,
        m: Int,
        yCount: Int,
    ): Int {
        if (yLeft.size < m) {
            val cap = maxOf(m, yLeft.size * 2)
            yLeft = IntArray(cap)
            yRight = IntArray(cap)
        }
        eventX.clear()
        eventCode.clear()
        for (r in 0 until m) {
            val yLo = maxOf(orthogonalStarts[r], oMin)
            val yHi = minOf(orthogonalEnds[r], oMax)
            yLeft[r] = partitionPoint(0, yCount) { yCoords[it] < yLo }
            yRight[r] = if (yHi >= oMax) {
                yCount - 1
            } else {
                partitionPoint(0, yCount) { yCoords[it] < yHi + 1L } - 1
            }
            val xLo = maxOf(entries[r], pMin)
            val xHi = minOf(ends[r], pMax)
            eventX.add(xLo)
            eventCode.add(r)
            if (xHi < pMax) {
                eventX.add(xHi + 1L)
                eventCode.add(r.inv())
            }
        }
        return eventX.size
    }

    @Suppress("LongParameterList")
    private fun segUpdate(node: Int, nl: Int, nr: Int, ql: Int, qr: Int, delta: Int) {
        if (ql <= nl && nr <= qr) {
            segAdd[node] += delta
        } else {
            val mid = (nl + nr) ushr 1
            if (ql <= mid) segUpdate(node shl 1, nl, mid, ql, qr, delta)
            if (qr > mid) segUpdate((node shl 1) or 1, mid + 1, nr, ql, qr, delta)
        }
        segMin[node] = if (nl == nr) {
            segAdd[node]
        } else {
            segAdd[node] + minOf(segMin[node shl 1], segMin[(node shl 1) or 1])
        }
    }
}
