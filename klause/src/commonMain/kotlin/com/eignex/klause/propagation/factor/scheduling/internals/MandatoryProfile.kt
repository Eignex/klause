package com.eignex.klause.propagation.factor.scheduling.internals

import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd

// Sums the compulsory parts `[lst, ect) = [s.max, s.min + d)` of present tasks into disjoint constant-level
// segments; Disjunctive uses it with capacity 1 and unit demand. Time-tabling after Aggoun and Beldiceanu,
// "Extending CHIP in order to solve complex scheduling and placement problems",
// Math. Comput. Modelling 17(7), 1993, https://doi.org/10.1016/0895-7177(93)90068-A.
internal class MandatoryProfile {
    private val times = LongArrayList()
    private val deltas = LongArrayList()
    private var sort = SchedulingSortScratch(0)
    internal var segFromA = emptyLongArray()
    internal var segToA = emptyLongArray()
    internal var segLevelA = emptyLongArray()
    internal var segMaxTreeA = emptyLongArray()
    internal var maxTreeBuilt = false
    internal var treeBuildStep = 0
    internal var queryActive = false
    internal var queryFirst = 0
    internal var queryLast = 0
    internal var queryLeft = 0
    internal var queryRight = 0
    internal var queryBest = 0L

    // Demand of the parts that run over Long.MAX_VALUE itself, which no segment reaches. Negative once it leaves the
    // long range.
    private var lastTimeLoad = 0L

    var segCount = 0
        private set

    // Peak load across all segments after a successful build, allowing callers to skip shaving when every task fits.
    var maxLevel = 0L
        private set

    // Start of the overloaded segment after a failed build, so callers can cite exactly the covering tasks.
    var overloadTime = 0L
        private set

    // Resulting bound from the latest `earliestFeasibleStart` / `latestFeasibleStart` query.
    var shavedBound = 0L
        internal set

    fun clear() {
        times.clear()
        deltas.clear()
        segCount = 0
        maxLevel = 0L
        maxTreeBuilt = false
        treeBuildStep = 0
        queryActive = false
        lastTimeLoad = 0L
        overloadTime = 0L
        shavedBound = 0L
    }

    // Every start is at most Long.MAX_VALUE, so tasks that overlap at all overlap by then and later ends stop there.
    fun addTask(lst: Long, est: Long, duration: Long, resource: Long) {
        if (duration <= 0L || resource <= 0L) return
        val ect = saturatedAdd(est, duration)
        if (est > Long.MAX_VALUE - duration && lastTimeLoad >= 0L) lastTimeLoad += resource
        if (lst < ect) {
            times.add(lst)
            deltas.add(resource)
            times.add(ect)
            deltas.add(-resource)
        }
    }

    // False as soon as a level exceeds cap.
    fun build(cap: Long): Boolean {
        segCount = 0
        maxLevel = 0L
        maxTreeBuilt = false
        treeBuildStep = 0
        queryActive = false
        val count = times.size
        if (count == 0) return lastTimeFits(cap)
        if (sort.capacity < count) {
            val capacity = maxOf(count, sort.capacity * 2)
            sort = SchedulingSortScratch(capacity)
            segFromA = LongArray(capacity)
            segToA = LongArray(capacity)
            segLevelA = LongArray(capacity)
        }
        val order = sort.sort(count) { a, b ->
            val byTime = times[a].compareTo(times[b])
            if (byTime != 0) byTime else deltas[a].compareTo(deltas[b])
        }
        var level = 0L
        var cursor = times[order[0]]
        for (idx in 0 until count) {
            val event = order[idx]
            val t = times[event]
            if (t > cursor && level > 0) {
                segFromA[segCount] = cursor
                segToA[segCount] = t
                segLevelA[segCount] = level
                if (level > maxLevel) maxLevel = level
                segCount++
            }
            level += deltas[event]
            cursor = t
            // Parts ending at `t` leave before others join, so only a sum past the long range turns negative.
            val settled = idx == count - 1 || times[order[idx + 1]] != t
            if (level < 0L || (settled && level > cap)) {
                overloadTime = t
                return false
            }
        }
        return lastTimeFits(cap)
    }

    private fun lastTimeFits(cap: Long): Boolean {
        if (lastTimeLoad == 0L || lastTimeLoad in 1L..cap) return true
        overloadTime = Long.MAX_VALUE
        return false
    }

    // Range maximum over overlapping segments via a lazily built bottom-up segment tree, charging `onStep`
    // across tree construction and query levels so height pruning stays O(log segCount) per query.
    @Suppress("ReturnCount")
    inline fun maxLevelOver(from: Long, to: Long, onStep: () -> Unit = {}): Long {
        if (from >= to || segCount == 0) return 0L
        val first = firstSegmentEndingAfter(from)
        if (first >= segCount || segFromA[first] >= to) return 0L
        val last = lastSegmentStartingBefore(to)
        if (first == last) return segLevelA[first]
        if (!maxTreeBuilt) buildMaxTree(onStep)
        return queryMaxTree(first, last, onStep)
    }

    internal inline fun buildMaxTree(onStep: () -> Unit) {
        val m = segCount
        val needed = m * 2
        if (segMaxTreeA.size < needed) {
            segMaxTreeA = LongArray(maxOf(needed, segMaxTreeA.size * 2))
        }
        var step = treeBuildStep
        val total = needed - 1
        try {
            while (step < m) {
                onStep()
                segMaxTreeA[m + step] = segLevelA[step]
                step++
            }
            while (step < total) {
                onStep()
                val node = total - step
                val left = segMaxTreeA[node shl 1]
                val right = segMaxTreeA[(node shl 1) or 1]
                segMaxTreeA[node] = if (left >= right) left else right
                step++
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            treeBuildStep = step
            throw interrupted
        }
        treeBuildStep = 0
        maxTreeBuilt = true
    }

    internal inline fun queryMaxTree(first: Int, last: Int, onStep: () -> Unit): Long {
        var left: Int
        var right: Int
        var best: Long
        if (queryActive && queryFirst == first && queryLast == last) {
            left = queryLeft
            right = queryRight
            best = queryBest
        } else {
            queryActive = false
            left = first + segCount
            right = last + 1 + segCount
            best = 0L
        }
        try {
            while (left < right) {
                onStep()
                if ((left and 1) != 0) {
                    val level = segMaxTreeA[left++]
                    if (level > best) best = level
                }
                if ((right and 1) != 0) {
                    val level = segMaxTreeA[--right]
                    if (level > best) best = level
                }
                left = left ushr 1
                right = right ushr 1
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            queryActive = true
            queryFirst = first
            queryLast = last
            queryLeft = left
            queryRight = right
            queryBest = best
            throw interrupted
        }
        queryActive = false
        return best
    }

    // Finds the earliest feasible start in `[start, maxStart]` by jumping past each overloaded segment in
    // O(log(segCount) + segments crossed). Returns false if no start in `[start, maxStart]` fits.
    @Suppress("LongParameterList")
    inline fun earliestFeasibleStart(
        start: Long,
        maxStart: Long,
        d: Long,
        r: Long,
        cap: Long,
        ownsMandatory: Boolean,
        lstI: Long,
        ectI: Long,
        onStep: () -> Unit,
    ): Boolean {
        val maxRoom = cap - r
        var s = start
        var k = firstSegmentEndingAfter(s)
        while (s <= maxStart) {
            val end = saturatedAdd(s, d)
            var j = k
            var jumped = false
            while (j < segCount && segFromA[j] < end) {
                onStep()
                var effective = segLevelA[j]
                if (ownsMandatory && segFromA[j] >= lstI && segToA[j] <= ectI) effective -= r
                if (effective > maxRoom) {
                    s = segToA[j]
                    k = j + 1
                    jumped = true
                    break
                }
                j++
            }
            if (!jumped) {
                shavedBound = s
                return true
            }
        }
        shavedBound = saturatedAdd(maxStart, 1L)
        return false
    }

    // Finds the latest feasible start in `[minStart, maxStart]` by jumping backward past each overloaded
    // segment in O(log(segCount) + segments crossed). Returns false if no start in `[minStart, maxStart]` fits.
    @Suppress("LongParameterList")
    inline fun latestFeasibleStart(
        maxStart: Long,
        minStart: Long,
        d: Long,
        r: Long,
        cap: Long,
        ownsMandatory: Boolean,
        lstI: Long,
        ectI: Long,
        onStep: () -> Unit,
    ): Boolean {
        val maxRoom = cap - r
        var s = maxStart
        var k = lastSegmentStartingBefore(saturatedAdd(s, d))
        while (s >= minStart) {
            var j = k
            var jumped = false
            while (j >= 0 && segToA[j] > s) {
                onStep()
                var effective = segLevelA[j]
                if (ownsMandatory && segFromA[j] >= lstI && segToA[j] <= ectI) effective -= r
                if (effective > maxRoom) {
                    if (segFromA[j] < Long.MIN_VALUE + d) {
                        shavedBound = if (minStart > Long.MIN_VALUE) minStart - 1L else Long.MIN_VALUE
                        return false
                    }
                    s = segFromA[j] - d
                    k = j - 1
                    jumped = true
                    break
                }
                j--
            }
            if (!jumped) {
                shavedBound = s
                return true
            }
        }
        shavedBound = if (minStart > Long.MIN_VALUE) minStart - 1L else Long.MIN_VALUE
        return false
    }

    // Segments are sorted by time. This runs once per task per propagation, and a linear scan dominates
    // dense-Cumulative profiles.
    internal fun firstSegmentEndingAfter(time: Long): Int = partitionPoint(0, segCount) { segToA[it] <= time }

    internal fun lastSegmentStartingBefore(time: Long): Int = partitionPoint(0, segCount) { segFromA[it] < time } - 1
}
