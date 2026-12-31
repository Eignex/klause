package com.eignex.klause.ir.intdomain

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntConsumer
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.defaultDomainStorageSettings
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.LongArrayList

// Flattened sorted disjoint present runs [lo0,hi0, lo1,hi1, …]: at least two runs, strict gaps between them,
// runs[0] == min and runs[last] == max.
@InternalKlauseApi
class RunsDomain(
    override val min: Long,
    override val max: Long,
    @PublishedApi
    internal val runs: LongArray,
    storage: DomainStorageSettings = defaultDomainStorageSettings,
) :
    AbstractIntDomain(storage),
    IntSpan {
    override fun withStorage(settings: DomainStorageSettings): IntDomain =
        if (storage == settings) this else RunsDomain(min, max, runs, settings)

    val storedEndpointCount: Int get() = runs.size

    init {
        require(min <= max) { "Empty domain: $min..$max" }
        require(runs.size >= 4 && runs.size % 2 == 0) { "RunsDomain needs >= 2 runs" }
    }

    // Exact present count, saturated at Long.MAX_VALUE (a single run may span beyond 63 bits, making
    // even the Long sum wrap; one wrapped addend is always negative, so the check catches it).
    private val exactSize: Long = run {
        var s = 0L
        var k = 0
        while (k < runs.size) {
            val len = runs[k + 1] - runs[k] + 1
            s = if (len < 0L || s + len < 0L) Long.MAX_VALUE else s + len
            if (s == Long.MAX_VALUE) break
            k += 2
        }
        s
    }

    // Declines past Int range (a run may span more than 32 bits); such a domain is never enumerated.
    override fun spanOrNull(maxValues: Long): IntSpan? =
        if (exactSize <= minOf(maxValues, Int.MAX_VALUE.toLong())) this else null

    override val size: Int = exactSize.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

    override val valueCount: Long get() = exactSize

    // Gap counts can exceed signed-word range even when the survivors are enumerable.
    override val holeCount: Long = run {
        var holes = 0L
        var k = 2
        while (k < runs.size) {
            val gap = runs[k] - runs[k - 1] - 1
            holes = if (gap < 0L || holes > Long.MAX_VALUE - gap) Long.MAX_VALUE else holes + gap
            k += 2
        }
        holes
    }

    // Index of the run containing value, or -1. Assumes value in min..max.
    private fun runIndexContaining(value: Long): Int {
        val run = partitionPoint(0, runs.size shr 1) { runs[it shl 1] <= value } - 1
        return if (run >= 0 && value <= runs[(run shl 1) + 1]) run else -1
    }

    // Smallest run index k with runs[2k+1] >= from.
    private fun runFirstEndGe(from: Long): Int = partitionPoint(0, runs.size shr 1) { runs[(it shl 1) + 1] < from }

    fun copyRuns(): LongArray = runs.copyOf()

    @InternalKlauseApi
    fun hasSameRuns(other: RunsDomain): Boolean = runs.contentEquals(other.runs)

    @InternalKlauseApi
    fun runEqualsAt(index: Int, lo: Long, hi: Long): Boolean =
        index + 1 < runs.size && runs[index] == lo && runs[index + 1] == hi

    override fun forEachRunWhile(action: RunPredicate): Boolean {
        var k = 0
        while (k < runs.size) {
            if (!action.accept(runs[k], runs[k + 1])) return false
            k += 2
        }
        return true
    }

    override fun contains(value: Long): Boolean = value in min..max && runIndexContaining(value) >= 0

    // The interface defaults binary-search positions in `0 until size`; on a saturated count that
    // misses every value past index Int.MAX_VALUE and returns a wrong neighbour. Search the runs
    // instead — exact at any width, and O(log runs) rather than O(log size) valueAt walks.
    override fun lower(value: Long): Long {
        if (value > max) return max
        val cand = value - 1
        if (cand in this) return cand
        // Last run starting below value; its end is the nearest present value on the left (the run
        // cannot reach cand, or the fast path above would have hit).
        val run = (partitionPoint(0, runs.size shr 1) { runs[it shl 1] < value } - 1).coerceAtLeast(0)
        return minOf(runs[(run shl 1) + 1], cand)
    }

    override fun higher(value: Long): Long {
        if (value < min) return min
        val cand = value + 1
        if (cand in this) return cand
        // First run starting above value; its start is the nearest present value on the right.
        val count = runs.size shr 1
        val run = partitionPoint(0, count) { runs[it shl 1] <= value }.coerceAtMost(count - 1)
        return runs[run shl 1]
    }

    override fun valueAt(i: Int): Long {
        var rem = i
        var k = 0
        while (k < runs.size) {
            val len = runs[k + 1] - runs[k] + 1
            if (rem < len) return runs[k] + rem
            // Only reached when rem >= len, so len <= rem <= Int.MAX and this narrowing is exact.
            rem -= len.toInt()
            k += 2
        }
        error("valueAt($i) out of range; size=$size")
    }

    override fun excludeValue(value: Long): IntDomain {
        if (!contains(value)) return this
        val k = runIndexContaining(value)
        val rlo = runs[k shl 1]
        val rhi = runs[(k shl 1) + 1]
        val out = LongArrayList(runs.size + 2)
        out.addAll(runs, 0, k shl 1)
        when {
            // A singleton run vanishes entirely: emit nothing for it.
            rlo == rhi -> Unit

            value == rlo -> {
                out.add(rlo + 1)
                out.add(rhi)
            }

            value == rhi -> {
                out.add(rlo)
                out.add(rhi - 1)
            }

            else -> {
                out.add(rlo)
                out.add(value - 1)
                out.add(value + 1)
                out.add(rhi)
            }
        }
        out.addAll(runs, (k + 1) shl 1, runs.size)
        return intDomainFromRuns(out, storage)
    }

    override fun withMinAtLeast(newMin: Long): IntDomain {
        if (newMin <= min) return this
        check(newMin <= max) { "withMinAtLeast($newMin) empties domain [$min..$max]" }
        val first = runFirstEndGe(newMin) shl 1
        val out = LongArrayList(runs.size - first)
        out.add(maxOf(newMin, runs[first]))
        out.addAll(runs, first + 1, runs.size)
        return intDomainFromRuns(out, storage)
    }

    override fun withMaxAtMost(newMax: Long): IntDomain {
        if (newMax >= max) return this
        check(newMax >= min) { "withMaxAtMost($newMax) empties domain [$min..$max]" }
        val first = runFirstEndGe(newMax) shl 1
        val end = if (runs[first] > newMax) first else first + 2
        val out = LongArrayList(end)
        out.addAll(runs, 0, end - 1)
        out.add(minOf(newMax, runs[end - 1]))
        return intDomainFromRuns(out, storage)
    }

    override fun includeInteriorValue(value: Long): IntDomain {
        require(value > min && value < max) { "includeInteriorValue($value) outside ($min, $max)" }
        // A touching endpoint becomes interior. Each open side needs a new endpoint at value.
        val right = runFirstEndGe(value) shl 1
        val touchLeft = value == runs[right - 1] + 1
        val touchRight = value == runs[right] - 1
        val out = LongArrayList(runs.size + 2)
        out.addAll(runs, 0, if (touchLeft) right - 1 else right)
        if (!touchLeft) out.add(value)
        if (!touchRight) out.add(value)
        out.addAll(runs, if (touchRight) right + 1 else right, runs.size)
        return intDomainFromRuns(out, storage)
    }

    override fun includeInteriorValues(values: LongArray, count: Int): IntDomain {
        require(count in 0..values.size)
        if (count == 0) return this
        if (count == 1) return includeInteriorValue(values[0])
        val out = LongArrayList(runs.size + count * 2)
        var curLo = runs[0]
        var curHi = runs[1]
        var ri = 2
        var vi = 0
        while (ri < runs.size || vi < count) {
            val nextLo: Long
            val nextHi: Long
            if (vi < count && (ri >= runs.size || values[vi] < runs[ri])) {
                val v = values[vi]
                require(v > min && v < max) { "includeInteriorValues($v) outside ($min, $max)" }
                if (vi > 0) require(v > values[vi - 1]) { "includeInteriorValues must be strictly sorted" }
                require(v > curHi) { "includeInteriorValues($v): not a hole" }
                nextLo = v
                nextHi = v
                vi++
            } else {
                nextLo = runs[ri]
                nextHi = runs[ri + 1]
                ri += 2
            }
            if (nextLo == curHi + 1L) {
                curHi = nextHi
            } else {
                out.add(curLo)
                out.add(curHi)
                curLo = nextLo
                curHi = nextHi
            }
        }
        out.add(curLo)
        out.add(curHi)
        return intDomainFromRuns(out, storage)
    }

    override fun forEach(action: IntConsumer) = walkValues { action.accept(it) }

    @InternalKlauseApi
    inline fun walkValues(visit: (Long) -> Unit) {
        var k = 0
        while (k < runs.size) {
            var v = runs[k]
            val hi = runs[k + 1]
            while (true) {
                visit(v)
                if (v == hi) break
                v++
            }
            k += 2
        }
    }

    override fun forEachHoleInRange(lo: Long, hi: Long, action: IntConsumer) {
        val from = if (lo > min) lo else min
        val to = if (hi < max) hi else max
        if (from > to) return
        val rcount = runs.size shr 1
        var k = runFirstEndGe(from)
        var pos = from
        while (pos <= to && k < rcount) {
            val rlo = runs[k shl 1]
            if (pos < rlo) {
                val emitTo = if (rlo - 1 < to) rlo - 1 else to
                while (pos <= emitTo) {
                    action.accept(pos)
                    pos++
                }
            } else {
                pos = runs[(k shl 1) + 1] + 1 // skip the present run
                k++
            }
        }
    }

    override fun toString(): String {
        val sb = StringBuilder("IntDomain($min..$max runs[")
        var k = 0
        while (k < runs.size) {
            if (k > 0) sb.append(",")
            sb.append(runs[k]).append("..").append(runs[k + 1])
            k += 2
        }
        return sb.append("])").toString()
    }
}
