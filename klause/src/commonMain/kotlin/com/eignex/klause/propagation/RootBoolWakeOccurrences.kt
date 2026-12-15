package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ScanMeter
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.Bits
import com.eignex.util.collections.MutableIntObjectMap

internal class RootBoolWakeOccurrences(
    private val problem: Problem,
    private val propagators: Array<out Propagator>,
) {
    private val first = IntArray(problem.numBoolVars) { -1 }
    private val last = IntArray(problem.numBoolVars)
    private val counts = IntArray(problem.numBoolVars)
    private var largeCounts: MutableIntObjectMap<Long>? = null
    private val unsorted = Bits(problem.numFactors)
    private val interior = IntArray(problem.numBoolVars) { -1 }
    private val hasWindows = Bits(problem.numBoolVars)

    init {
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            var previous = -1
            for (variable in problem.factors[fid].boolVars) {
                if (first[variable] < 0) first[variable] = fid
                last[variable] = fid
                recordOccurrence(variable)
                if (variable < previous) unsorted.set(fid)
                previous = variable
            }
        }
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            for (variable in problem.factors[fid].boolVars) {
                val lo = first[variable]
                val hi = last[variable]
                if (fid != lo && fid != hi) recordInterior(variable, fid, lo, hi)
            }
        }
    }

    private fun recordOccurrence(variable: Int) {
        if (counts[variable] < Int.MAX_VALUE) {
            counts[variable]++
        } else {
            val overflow = largeCounts ?: MutableIntObjectMap<Long>().also { largeCounts = it }
            overflow.put(variable, (overflow[variable] ?: Int.MAX_VALUE.toLong()) + 1)
        }
    }

    // Keep a single interior ID exactly. A window mask bounds storage for longer lists.
    private fun recordInterior(variable: Int, fid: Int, lo: Int, hi: Int) {
        val width = windowWidth(lo, hi)
        val previous = interior[variable]
        val windows = if (hasWindows.get(variable)) {
            previous
        } else {
            if (previous < 0 || previous == fid) {
                interior[variable] = fid
                return
            }
            hasWindows.set(variable)
            1 shl ((previous - lo) / width)
        }
        interior[variable] = windows or (1 shl ((fid - lo) / width))
    }

    fun count(variable: Int): Long = largeCounts?.get(variable) ?: counts[variable].toLong()

    inline fun forEachWake(
        variable: Int,
        through: Int,
        scan: ScanMeter,
        isQueued: (Int) -> Boolean,
        wake: (Int) -> Unit,
    ) {
        val lo = first[variable]
        if (lo < 0 || lo > through) return
        val hi = last[variable]
        if (!isQueued(lo)) wake(lo)
        if (lo == hi) return

        if (hasWindows.get(variable)) {
            scanWindows(variable, through, scan, isQueued, wake)
        } else {
            val middle = interior[variable]
            if (middle in 0..through && !isQueued(middle)) wake(middle)
        }
        if (hi <= through && !isQueued(hi)) wake(hi)
    }

    private inline fun scanWindows(
        variable: Int,
        through: Int,
        scan: ScanMeter,
        isQueued: (Int) -> Boolean,
        wake: (Int) -> Unit,
    ) {
        val lo = first[variable]
        val hi = last[variable]
        var windows = interior[variable]
        val width = windowWidth(lo, hi)
        while (windows != 0) {
            val window = windows.countTrailingZeroBits()
            val base = lo + window * width
            val start = maxOf(lo + 1, base)
            if (start > through) break
            val end = base + minOf(width - 1, hi - 1 - base, through - base)
            for (fid in start..end) {
                if (!scan.visit(1L)) throw FinitePropagationInterrupted()
                if (!isQueued(fid) && readsVariable(fid, variable, scan)) wake(fid)
            }
            windows = windows and (windows - 1)
        }
    }

    private fun readsVariable(fid: Int, variable: Int, scan: ScanMeter): Boolean {
        if (!isWakeSource(propagators[fid])) return false
        val readers = problem.factors[fid].boolVars
        if (!unsorted.get(fid)) return readers.binarySearchInt(variable) >= 0
        for (reader in readers) {
            if (!scan.visit(1L)) throw FinitePropagationInterrupted()
            if (reader == variable) return true
        }
        return false
    }
}

private fun isWakeSource(propagator: Propagator): Boolean =
    propagator !== NoPropagator && propagator.initialBoolWatchers == null

private fun windowWidth(first: Int, last: Int): Int = (last - first) / Int.SIZE_BITS + 1
