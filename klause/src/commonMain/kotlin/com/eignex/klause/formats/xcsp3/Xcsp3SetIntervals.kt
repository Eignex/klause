package com.eignex.klause.formats.xcsp3

import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.mergeIntervals

internal fun parseSetCondition(operand: String): List<IntRange> = when {
    operand.startsWith("{") && operand.endsWith("}") ->
        normalizeSetIntervals(parseSetIntervals(operand.substring(1, operand.lastIndex)))

    ".." in operand -> listOf(parseSetInterval(operand))
    else -> throw UnsupportedXcsp3Exception("invalid set condition operand '$operand'")
}

internal fun parseSetIntervals(body: String): List<IntRange> =
    body.split(',').mapNotNull { raw ->
        val token = raw.trim()
        if (token.isEmpty()) null else parseSetInterval(token)
    }

internal fun parseSetInterval(token: String): IntRange {
    val separator = token.indexOf("..")
    if (separator < 0) {
        val value = token.toInt()
        return value..value
    }
    require(token.indexOf("..", separator + 2) < 0) { "invalid set range '$token'" }
    val lo = token.substring(0, separator).trim().toInt()
    val hi = token.substring(separator + 2).trim().toInt()
    require(lo <= hi) { "invalid set range '$token'" }
    return lo..hi
}

internal fun normalizeSetIntervals(intervals: List<IntRange>): List<IntRange> {
    if (intervals.size < 2) return buildList(intervals.size) { addAll(intervals) }
    val lo = LongArrayList(intervals.size)
    val hi = LongArrayList(intervals.size)
    for (interval in intervals) {
        lo.add(interval.first.toLong())
        hi.add(interval.last.toLong())
    }
    val union = mergeIntervals(lo, hi)
    return object : AbstractList<IntRange>() {
        override val size: Int get() = union.lo.size
        override fun get(index: Int): IntRange = union.lo[index].toInt()..union.hi[index].toInt()
    }
}

// The public member list keeps source order and duplicates without allocating each member.
internal class SetIntervalValues(intervals: List<IntRange>) : AbstractList<Int>() {
    private val runs = ArrayList<IntRange>()
    private val ends: LongArray
    val normalized = normalizeSetIntervals(intervals)

    init {
        for (next in intervals) {
            val last = runs.lastOrNull()
            if (last != null && next.first.toLong() == last.last.toLong() + 1L) {
                runs[runs.lastIndex] = last.first..next.last
            } else {
                runs.add(next)
            }
        }
        var count = 0L
        ends = LongArray(runs.size) { i ->
            count += runs[i].last.toLong() - runs[i].first + 1L
            count
        }
    }

    private val memberCount: Long get() = ends.lastOrNull() ?: 0L

    override val size: Int get() {
        check(memberCount <= Int.MAX_VALUE) { "set is too large for a member list; use intervals" }
        return memberCount.toInt()
    }

    override fun get(index: Int): Int {
        if (index < 0 || index >= size) throw IndexOutOfBoundsException("set member index $index")
        val found = ends.binarySearchLong(index.toLong() + 1L)
        val run = if (found >= 0) found else -found - 1
        val offset = if (run == 0) 0L else ends[run - 1]
        return (runs[run].first.toLong() + index - offset).toInt()
    }

    fun sameMembers(other: List<Int>): Boolean = when (other) {
        is SetIntervalValues -> runs == other.runs
        else -> memberCount == other.size.toLong() && super.equals(other)
    }
}
