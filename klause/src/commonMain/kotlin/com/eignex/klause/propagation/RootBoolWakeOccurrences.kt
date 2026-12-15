package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.Bits

internal class RootBoolWakeOccurrences(
    private val problem: Problem,
    private val propagators: Array<out Propagator>,
) {
    private val first = IntArray(problem.numBoolVars) { -1 }
    private val last = IntArray(problem.numBoolVars)
    private val counts = LongArray(problem.numBoolVars)
    private val unsorted = Bits(problem.numFactors)
    private val occupied = IntArray(problem.numBoolVars)

    init {
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            var previous = -1
            for (variable in problem.factors[fid].boolVars) {
                if (first[variable] < 0) first[variable] = fid
                last[variable] = fid
                counts[variable]++
                if (variable < previous) unsorted.set(fid)
                previous = variable
            }
        }
        // A word per variable bounds storage even when the source has many occurrences.
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            for (variable in problem.factors[fid].boolVars) {
                val lo = first[variable]
                val hi = last[variable]
                if (fid != lo && fid != hi) {
                    val window = (fid - lo) / windowWidth(lo, hi)
                    occupied[variable] = occupied[variable] or (1 shl window)
                }
            }
        }
    }

    fun count(variable: Int): Long = counts[variable]

    inline fun forEachWake(
        variable: Int,
        through: Int,
        work: FinitePropagationWork,
        isQueued: (Int) -> Boolean,
        wake: (Int) -> Unit,
    ) {
        val lo = first[variable]
        if (lo < 0 || lo > through) return
        val hi = last[variable]
        if (!isQueued(lo)) wake(lo)
        if (lo == hi) return

        var windows = occupied[variable]
        val width = windowWidth(lo, hi)
        while (windows != 0) {
            val window = windows.countTrailingZeroBits()
            val base = lo + window * width
            val start = maxOf(lo + 1, base)
            if (start > through) break
            val end = base + minOf(width - 1, hi - 1 - base, through - base)
            for (fid in start..end) {
                work.check()
                if (!isQueued(fid) && readsVariable(fid, variable, work)) wake(fid)
            }
            windows = windows and (windows - 1)
        }
        if (hi <= through && !isQueued(hi)) wake(hi)
    }

    private fun readsVariable(fid: Int, variable: Int, work: FinitePropagationWork): Boolean {
        if (!isWakeSource(propagators[fid])) return false
        val readers = problem.factors[fid].boolVars
        if (!unsorted.get(fid)) return readers.binarySearchInt(variable) >= 0
        for (reader in readers) {
            work.check()
            if (reader == variable) return true
        }
        return false
    }
}

private fun isWakeSource(propagator: Propagator): Boolean =
    propagator !== NoPropagator && propagator.initialBoolWatchers == null

private fun windowWidth(first: Int, last: Int): Int = (last - first) / Int.SIZE_BITS + 1
