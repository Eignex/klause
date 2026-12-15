package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem

internal class RootBoolWakeOccurrences private constructor(
    private val problem: Problem,
    private val propagators: Array<out Propagator>,
    private val first: IntArray,
    private val last: IntArray,
    private val occupied: IntArray,
) {
    inline fun forEach(variable: Int, wake: (Int) -> Unit) {
        val lo = first[variable]
        if (lo < 0) return
        val hi = last[variable]
        visitFactor(lo, variable, wake)
        if (lo == hi) return

        var windows = occupied[variable]
        val width = windowWidth(lo, hi)
        while (windows != 0) {
            val window = windows.countTrailingZeroBits()
            val base = lo + window * width
            val start = maxOf(lo + 1, base)
            val end = base + minOf(width - 1, hi - 1 - base)
            for (fid in start..end) visitFactor(fid, variable, wake)
            windows = windows and (windows - 1)
        }
        visitFactor(hi, variable, wake)
    }

    private inline fun visitFactor(fid: Int, variable: Int, wake: (Int) -> Unit) {
        if (!isWakeSource(propagators[fid])) return
        for (reader in problem.factors[fid].boolVars) if (reader == variable) wake(fid)
    }

    companion object {
        fun build(problem: Problem, propagators: Array<out Propagator>): RootBoolWakeOccurrences {
            val first = IntArray(problem.numBoolVars) { -1 }
            val last = IntArray(problem.numBoolVars)
            forEachOccurrence(problem, propagators) { variable, fid ->
                if (first[variable] < 0) first[variable] = fid
                last[variable] = fid
            }
            // A word per variable bounds storage even when the source has many occurrences.
            val occupied = IntArray(problem.numBoolVars)
            forEachOccurrence(problem, propagators) { variable, fid ->
                val lo = first[variable]
                val hi = last[variable]
                if (fid != lo && fid != hi) {
                    val window = (fid - lo) / windowWidth(lo, hi)
                    occupied[variable] = occupied[variable] or (1 shl window)
                }
            }
            return RootBoolWakeOccurrences(problem, propagators, first, last, occupied)
        }

        private inline fun forEachOccurrence(
            problem: Problem,
            propagators: Array<out Propagator>,
            visit: (variable: Int, fid: Int) -> Unit,
        ) {
            for (fid in propagators.indices) {
                if (!isWakeSource(propagators[fid])) continue
                for (variable in problem.factors[fid].boolVars) visit(variable, fid)
            }
        }
    }
}

private fun isWakeSource(propagator: Propagator): Boolean =
    propagator !== NoPropagator && propagator.initialBoolWatchers == null

private fun windowWidth(first: Int, last: Int): Int = (last - first) / Int.SIZE_BITS + 1
