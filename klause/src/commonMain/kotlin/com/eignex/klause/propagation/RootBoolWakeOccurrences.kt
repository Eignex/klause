package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ScanMeter
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.Bits
import com.eignex.util.collections.MutableIntObjectMap

private const val WAKE_PAGE_SHIFT = 10
private const val WAKE_PAGE_SIZE = 1 shl WAKE_PAGE_SHIFT
private const val WAKE_PAGE_MASK = WAKE_PAGE_SIZE - 1

internal class RootBoolWakeOccurrences(
    private val problem: Problem,
    private val propagators: Array<out Propagator>,
) {
    private val first = IntArray(problem.numBoolVars) { -1 }
    private val tails = arrayOfNulls<TailPage>(
        ((problem.numBoolVars.toLong() + WAKE_PAGE_MASK) shr WAKE_PAGE_SHIFT).toInt(),
    )
    private var largeCounts: MutableIntObjectMap<Long>? = null
    private val unsorted = Bits(problem.numFactors)
    private val hasWindows = Bits(problem.numBoolVars)

    init {
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            var previous = -1
            for (variable in problem.factors[fid].boolVars) {
                if (first[variable] < 0) first[variable] = fid else recordRepeat(variable, fid)
                if (variable < previous) unsorted.set(fid)
                previous = variable
            }
        }
        for (fid in propagators.indices) {
            if (!isWakeSource(propagators[fid])) continue
            for (variable in problem.factors[fid].boolVars) {
                val page = tails[variable shr WAKE_PAGE_SHIFT] ?: continue
                val lo = first[variable]
                val hi = page.last[variable and WAKE_PAGE_MASK]
                if (hi >= 0 && fid != lo && fid != hi) recordInterior(page, variable, fid, lo, hi)
            }
        }
    }

    private fun recordRepeat(variable: Int, fid: Int) {
        val index = variable shr WAKE_PAGE_SHIFT
        val page = tails[index] ?: TailPage(minOf(WAKE_PAGE_SIZE, first.size - (index shl WAKE_PAGE_SHIFT)))
            .also { tails[index] = it }
        val slot = variable and WAKE_PAGE_MASK
        page.last[slot] = fid
        if (page.repeats[slot] < Int.MAX_VALUE - 1) {
            page.repeats[slot]++
        } else {
            val overflow = largeCounts ?: MutableIntObjectMap<Long>().also { largeCounts = it }
            overflow.put(variable, (overflow[variable] ?: Int.MAX_VALUE.toLong()) + 1)
        }
    }

    // Keep a single interior ID exactly. A window mask bounds storage for longer lists.
    private fun recordInterior(page: TailPage, variable: Int, fid: Int, lo: Int, hi: Int) {
        val positions = page.interior ?: IntArray(page.last.size) { -1 }.also { page.interior = it }
        val slot = variable and WAKE_PAGE_MASK
        val width = windowWidth(lo, hi)
        val previous = positions[slot]
        val windows = if (hasWindows.get(variable)) {
            previous
        } else {
            if (previous < 0 || previous == fid) {
                positions[slot] = fid
                return
            }
            hasWindows.set(variable)
            1 shl ((previous - lo) / width)
        }
        positions[slot] = windows or (1 shl ((fid - lo) / width))
    }

    fun count(variable: Int): Long {
        if (first[variable] < 0) return 0L
        val page = tails[variable shr WAKE_PAGE_SHIFT] ?: return 1L
        return largeCounts?.get(variable) ?: (1L + page.repeats[variable and WAKE_PAGE_MASK])
    }

    inline fun forEachWake(
        variable: Int,
        through: Int,
        scan: ScanMeter,
        isQueued: (Int) -> Boolean,
        wake: (Int) -> Unit,
    ) {
        val lo = first[variable]
        if (lo < 0 || lo > through) return
        if (!isQueued(lo)) wake(lo)
        val hi = lastAt(variable)
        if (hi < 0 || lo == hi) return

        val middle = interiorAt(variable)
        if (hasWindows.get(variable)) {
            scanWindows(variable, through, middle, scan, isQueued, wake)
        } else {
            if (middle in 0..through && !isQueued(middle)) wake(middle)
        }
        if (hi <= through && !isQueued(hi)) wake(hi)
    }

    private inline fun scanWindows(
        variable: Int,
        through: Int,
        mask: Int,
        scan: ScanMeter,
        isQueued: (Int) -> Boolean,
        wake: (Int) -> Unit,
    ) {
        val lo = first[variable]
        val hi = lastAt(variable)
        var windows = mask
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

    private fun lastAt(variable: Int): Int =
        tails[variable shr WAKE_PAGE_SHIFT]?.last?.get(variable and WAKE_PAGE_MASK) ?: -1

    private fun interiorAt(variable: Int): Int =
        tails[variable shr WAKE_PAGE_SHIFT]?.interior?.get(variable and WAKE_PAGE_MASK) ?: -1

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

    private class TailPage(size: Int) {
        val last = IntArray(size) { -1 }
        val repeats = IntArray(size)
        var interior: IntArray? = null
    }
}

private fun isWakeSource(propagator: Propagator): Boolean =
    propagator !== NoPropagator && propagator.initialBoolWatchers == null &&
        propagator !== IndexedPseudoBooleanPropagator

private fun windowWidth(first: Int, last: Int): Int = (last - first) / Int.SIZE_BITS + 1
