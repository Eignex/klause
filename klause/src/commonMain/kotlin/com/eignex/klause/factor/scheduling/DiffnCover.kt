package com.eignex.klause.factor.scheduling

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// The obstacles that together forbid a box a block of origins, reduced to what that block needs. Obstacle `k` forbids
// the columns `pEntry..pEnd` crossed with the rows `qEntry..qEnd`. The box may lie in the rows `rowFrom..rowTo`.
internal class DiffnCover(private val rowFrom: Long, private val rowTo: Long, private val visit: () -> Unit) {
    val box = IntArrayList()
    val pEntry = LongArrayList()
    val pEnd = LongArrayList()
    val qEntry = LongArrayList()
    val qEnd = LongArrayList()
    private val level = IntArrayList()
    private var from = 0L
    private var to = 0L

    // The part of each obstacle that `narrow` leaves it responsible for: the first and last column, then row.
    private var low = arrayOf(LongArray(0), LongArray(0))
    private var high = arrayOf(LongArray(0), LongArray(0))
    val pFrom: LongArray get() = low[COLUMNS]
    val pTo: LongArray get() = high[COLUMNS]
    val qFrom: LongArray get() = low[ROWS]
    val qTo: LongArray get() = high[ROWS]
    val size: Int get() = box.size

    @Suppress("LongParameterList")
    fun add(j: Int, firstColumn: Long, lastColumn: Long, firstRow: Long, lastRow: Long, establishedAt: Int) {
        box.add(j)
        pEntry.add(firstColumn)
        pEnd.add(lastColumn)
        qEntry.add(firstRow)
        qEnd.add(lastRow)
        level.add(establishedAt)
    }

    private fun hasColumn(k: Int, c: Long) = c >= pEntry[k] && c <= pEnd[k]
    private fun hasRow(k: Int, r: Long) = r >= qEntry[k] && r <= qEnd[k]

    // Whether obstacles no later than `latest`, `without` aside, forbid every row of column `c`.
    private fun covers(c: Long, latest: Int, without: Int = -1): Boolean {
        var row = rowFrom
        while (true) {
            var end = Long.MIN_VALUE
            for (k in 0 until size) {
                visit()
                if (k != without && level[k] in 0..latest && hasColumn(k, c) && hasRow(k, row)) {
                    end = maxOf(end, qEnd[k])
                }
            }
            if (end == Long.MIN_VALUE) return false
            if (end >= rowTo) return true
            row = end + 1L
        }
    }

    // The smallest column down to which every column below `start` stays covered by obstacles no later than `latest`.
    fun widenDown(start: Long, limit: Long, latest: Int): Long {
        var first = start
        while (first > limit && covers(first - 1L, latest)) {
            val c = first - 1L
            var next = limit
            for (k in 0 until size) {
                if (hasColumn(k, c)) next = maxOf(next, pEntry[k])
                else if (pEnd[k] < c) next = maxOf(next, pEnd[k] + 1L)
            }
            first = next
        }
        return first
    }

    fun widenUp(start: Long, limit: Long, latest: Int): Long {
        var last = start
        while (last < limit && covers(last + 1L, latest)) {
            val c = last + 1L
            var next = limit
            for (k in 0 until size) {
                if (hasColumn(k, c)) next = minOf(next, pEnd[k])
                else if (pEntry[k] > c) next = minOf(next, pEntry[k] - 1L)
            }
            last = next
        }
        return last
    }

    // Fixes the block to the columns `first..last` and drops the obstacles it does without, latest first.
    fun retain(first: Long, last: Long) {
        from = first
        to = last
        for (k in size - 1 downTo 0) if (pEnd[k] < from || pEntry[k] > to) removeAt(k)
        for (k in latestFirst()) {
            if (columns().all { covers(it, Int.MAX_VALUE, without = k) }) level[k] = DROPPED
        }
        for (k in size - 1 downTo 0) if (level[k] == DROPPED) removeAt(k)
    }

    private fun latestFirst(): List<Int> = (0 until size).sortedByDescending { level[it] }

    // The first column of every run over which the set of obstacles is constant.
    private fun columns(): List<Long> {
        val starts = LongArrayList()
        starts.add(from)
        for (k in 0 until size) {
            if (pEntry[k] > from && pEntry[k] <= to) starts.add(pEntry[k])
            if (pEnd[k] >= from && pEnd[k] < to) starts.add(pEnd[k] + 1L)
        }
        starts.sort()
        return (0 until starts.size).map { starts[it] }.distinct()
    }

    // How far past its bound the box's row may lie with the block still forbidden, using obstacles no later than it.
    fun reach(lower: Boolean, latest: Int): Long {
        val bound = if (lower) rowFrom else rowTo
        var reach = if (lower) Long.MIN_VALUE else Long.MAX_VALUE
        for (c in columns()) {
            var best = bound
            for (k in 0 until size) {
                visit()
                if (level[k] > latest || !hasColumn(k, c) || !hasRow(k, bound)) continue
                best = if (lower) minOf(best, qEntry[k]) else maxOf(best, qEnd[k])
            }
            reach = if (lower) maxOf(reach, best) else minOf(reach, best)
        }
        return reach
    }

    // Cuts every obstacle to the cells that no other one forbids, over the rows `firstRow..lastRow`. Where two overlap,
    // the side cut first keeps the slack, so sides go by `rank(k, columns, first)`, highest first.
    fun narrow(firstRow: Long, lastRow: Long, rank: (k: Int, columns: Boolean, first: Boolean) -> Int) {
        low = arrayOf(LongArray(size) { maxOf(pEntry[it], from) }, LongArray(size) { maxOf(qEntry[it], firstRow) })
        high = arrayOf(LongArray(size) { minOf(pEnd[it], to) }, LongArray(size) { minOf(qEnd[it], lastRow) })
        val ranks = IntArray(size * SIDES) { rank(it / SIDES, it and 2 == 0, it and 1 == 0) }
        for (side in ranks.indices.sortedByDescending { ranks[it] }) {
            val axis = if (side and 2 == 0) COLUMNS else ROWS
            cut(side / SIDES, axis, first = side and 1 == 0)
        }
    }

    // The set of other obstacles is constant between their ends, so only the lines next to an end can be the first that
    // needs `k`.
    private fun cut(k: Int, axis: Int, first: Boolean) {
        val lines = LongArrayList()
        lines.add(if (first) low[axis][k] else high[axis][k])
        for (j in 0 until size) {
            if (j == k) continue
            val before = if (first) low[axis][j] else low[axis][j] - 1L
            val after = if (first) high[axis][j] + 1L else high[axis][j]
            if (before in low[axis][k]..high[axis][k]) lines.add(before)
            if (after in low[axis][k]..high[axis][k]) lines.add(after)
        }
        lines.sort()
        val order = if (first) 0 until lines.size else lines.size - 1 downTo 0
        val needed = order.firstOrNull { !coveredWithout(k, axis, lines[it]) }
        check(needed != null) { "a retained obstacle must forbid a cell of its own" }
        (if (first) low else high)[axis][k] = lines[needed]
    }

    // Whether the other obstacles forbid every cell that `k` is responsible for on one line of `axis`.
    private fun coveredWithout(k: Int, axis: Int, line: Long): Boolean {
        val across = 1 - axis
        var cell = low[across][k]
        while (true) {
            var end = Long.MIN_VALUE
            for (j in 0 until size) {
                visit()
                if (j != k && line in low[axis][j]..high[axis][j] && cell in low[across][j]..high[across][j]) {
                    end = maxOf(end, high[across][j])
                }
            }
            if (end == Long.MIN_VALUE) return false
            if (end >= high[across][k]) return true
            cell = end + 1L
        }
    }

    private fun removeAt(k: Int) {
        for (list in arrayOf(pEntry, pEnd, qEntry, qEnd)) {
            list[k] = list[size - 1]
            list.truncateTo(size - 1)
        }
        level[k] = level[size - 1]
        level.truncateTo(size - 1)
        box[k] = box[size - 1]
        box.truncateTo(size - 1)
    }

    private companion object {
        const val DROPPED = -1
        const val COLUMNS = 0
        const val ROWS = 1
        const val SIDES = 4
    }
}
