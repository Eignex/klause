package com.eignex.klause.factor.scheduling.internals

import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.max
import kotlin.math.min

// Sums the compulsory parts `[lst, ect) = [s.max, s.min + d)` of present tasks into disjoint constant-level
// segments; Disjunctive uses it with capacity 1 and unit demand. Time-tabling after Aggoun and Beldiceanu,
// "Extending CHIP in order to solve complex scheduling and placement problems",
// Math. Comput. Modelling 17(7), 1993, https://doi.org/10.1016/0895-7177(93)90068-A.
internal class MandatoryProfile {
    private val times = LongArrayList()
    private val deltas = LongArrayList()
    private var sort = SchedulingSortScratch(0)
    private var segFromA = emptyLongArray()
    private var segToA = emptyLongArray()
    private var segLevelA = emptyLongArray()

    // Demand of the parts that run over Long.MAX_VALUE itself, which no segment reaches. Negative once it leaves the
    // long range.
    private var lastTimeLoad = 0L

    var segCount = 0
        private set

    // Start of the overloaded segment after a failed build, so callers can cite exactly the covering tasks.
    var overloadTime = 0L
        private set

    fun clear() {
        times.clear()
        deltas.clear()
        segCount = 0
        lastTimeLoad = 0L
        overloadTime = 0L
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

    fun maxLevelOver(from: Long, to: Long): Long {
        if (from >= to) return 0
        var best = 0L
        var k = firstSegmentEndingAfter(from)
        while (k < segCount && segFromA[k] < to) {
            if (segLevelA[k] > best) best = segLevelA[k]
            k++
        }
        return best
    }

    // With ownsMandatory, the task's own compulsory part `[lstI, ectI)` is discounted where it overlaps.
    fun overloadsAt(
        s: Long,
        sPlusD: Long,
        r: Long,
        cap: Long,
        ownsMandatory: Boolean,
        lstI: Long,
        ectI: Long,
    ): Boolean {
        var k = firstSegmentEndingAfter(s)
        while (k < segCount && segFromA[k] < sPlusD) {
            var effective = segLevelA[k]
            if (ownsMandatory) {
                val ovFrom = max(segFromA[k], lstI)
                val ovTo = min(segToA[k], ectI)
                if (ovFrom < ovTo) effective -= r
            }
            if (effective > cap - r) return true
            k++
        }
        return false
    }

    // Segments are sorted by time. This runs once per task per propagation, and a linear scan dominates
    // dense-Cumulative profiles.
    private fun firstSegmentEndingAfter(time: Long): Int = partitionPoint(0, segCount) { segToA[it] <= time }
}
