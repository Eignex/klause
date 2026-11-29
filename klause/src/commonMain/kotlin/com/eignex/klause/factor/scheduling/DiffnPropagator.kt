package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundAt
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd

// A compulsory-part sweep over both axes using minimum dimensions
// (after N. Beldiceanu and M. Carlsson, "Sweep as a Generic Pruning Technique Applied to the
// Non-overlapping Rectangles Constraint", CP 2001, https://doi.org/10.1007/3-540-45578-7_26).
internal class DiffnPropagator(
    val intVars: IntArray,
    xs: IntArray,
    ys: IntArray,
    widths: LongArray,
    heights: LongArray,
    widthVars: IntArray?,
    heightVars: IntArray?,
    private val nonStrict: Boolean,
    private val n: Int,
    private val varSize: Boolean,
) : Propagator {

    private val x = Axis(xs, widths, widthVars)
    private val y = Axis(ys, heights, heightVars)
    private val hasDegenerateFixedSize = !varSize &&
        (widths.any { it < 0L || (!nonStrict && it == 0L) } || heights.any { it < 0L || (!nonStrict && it == 0L) })

    private class Axis(val origins: IntArray, val sizes: LongArray, val sizeVars: IntArray?) {
        fun minimum(state: PropagationState, i: Int): Long =
            if (sizeVars == null) sizes[i] else state.intDomains[sizeVars[i]].min

        // An interval spanning zero is enough to withhold a non-strict pair conflict.
        fun canVanish(state: PropagationState, i: Int, min: Long): Boolean =
            min == 0L || (min < 0L && sizeVars != null && state.intDomains[sizeVars[i]].max >= 0L)
    }

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        Region(state, atTrail, atLevel, payload[0] == 0).apply {
            val bound = (payload[3].toLong() shl 32) or (payload[4].toLong() and 0xFFFFFFFFL)
            moved(payload[1], lower = payload[2] == 1, bound = bound)
        }.literals()

    // Rectangle origins and compulsory parts as of [atTrail] along one axis ([xAxis] primary), with the literals a
    // reason over them collects.
    private inner class Region(val state: PropagationState, val atTrail: Int, val atLevel: Int, xAxis: Boolean) {
        private val primary = if (xAxis) x else y
        private val orthogonal = if (xAxis) y else x
        private val pos = primary.origins
        private val opos = orthogonal.origins
        private val seen = IntHashSet()
        private val out = IntArrayList()

        private fun add(lit: Int) {
            if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
        }

        private fun lo(v: Int) = state.boundAt(v, lower = true, atTrail)
        private fun hi(v: Int) = state.boundAt(v, lower = false, atTrail)
        private fun ge(v: Int, need: Long) = add(state.boundLiteral(v, true, need, atTrail, atLevel))
        private fun le(v: Int, need: Long) = add(state.boundLiteral(v, false, need, atTrail, atLevel))
        private fun least(axis: Axis, i: Int): Long = axis.sizeVars?.let { lo(it[i]) } ?: axis.sizes[i]

        private fun citeSize(axis: Axis, i: Int, minimum: Long) {
            val v = axis.sizeVars?.get(i) ?: return
            ge(v, minimum)
            if (nonStrict && minimum < 0L) le(v, hi(v))
        }

        // Rectangle [i] can take no origin in primary columns [from]..[to]: every such placement, at every
        // orthogonal origin it has, meets the compulsory part of another rectangle.
        fun blocked(i: Int, from: Long, to: Long) {
            val width = least(primary, i)
            val height = least(orthogonal, i)
            val pHi = lastCell(to, width)
            val oLo = lo(opos[i])
            val oHi = hi(opos[i])
            val oLast = lastCell(oHi, height)
            ge(opos[i], oLo)
            le(opos[i], oHi)
            citeSize(primary, i, width)
            citeSize(orthogonal, i, height)
            val cover = if (varSize) ReasonCover(state) else null
            for (j in 0 until n) {
                state.finiteWork.check()
                if (j == i) continue
                val w = least(primary, j)
                val h = least(orthogonal, j)
                if (w <= 0L || h <= 0L) continue
                val cpLo = hi(pos[j])
                val cpHi = lastCell(lo(pos[j]), w)
                val coLo = hi(opos[j])
                val coHi = lastCell(lo(opos[j]), h)
                if (cpLo > cpHi || coLo > coHi) continue
                if (cpHi < from || cpLo > pHi || coHi < oLo || coLo > oLast) continue
                if (cover == null) citeObstacle(j)
                else cover.add(j, firstBlockedOrigin(cpLo, width), cpHi, firstBlockedOrigin(coLo, height), coHi)
            }
            cover?.cite(from, to, oLo, oHi, ::citeObstacle)
        }

        private fun citeObstacle(i: Int) {
            le(pos[i], hi(pos[i]))
            ge(pos[i], lo(pos[i]))
            le(opos[i], hi(opos[i]))
            ge(opos[i], lo(opos[i]))
            citeSize(primary, i, least(primary, i))
            citeSize(orthogonal, i, least(orthogonal, i))
        }

        // [i]'s origin moved to [bound] ([lower]) past columns it could not take.
        fun moved(i: Int, lower: Boolean, bound: Long) {
            if (lower) {
                ge(pos[i], lo(pos[i]))
                blocked(i, lo(pos[i]), bound - 1)
            } else {
                le(pos[i], hi(pos[i]))
                blocked(i, bound + 1, hi(pos[i]))
            }
        }

        // [i] has no column left: every column of its range is blocked.
        fun stuck(i: Int) {
            ge(pos[i], lo(pos[i]))
            le(pos[i], hi(pos[i]))
            blocked(i, lo(pos[i]), hi(pos[i]))
        }

        fun ownDomain(v: Int) {
            ge(v, lo(v))
            le(v, hi(v))
        }

        fun pair(i: Int, j: Int) {
            citeBox(i)
            citeBox(j)
        }

        private fun citeBox(i: Int) {
            ownDomain(pos[i])
            ownDomain(opos[i])
            citeSize(primary, i, least(primary, i))
            citeSize(orthogonal, i, least(orthogonal, i))
        }

        fun literals(): IntArray = out.toIntArray()
    }

    // A strip stays blocked through the earliest end of its orthogonal cover.
    private class ReasonCover(private val state: PropagationState) {
        private val boxes = IntArrayList()
        private val xStart = LongArrayList()
        private val xEnd = LongArrayList()
        private val yStart = LongArrayList()
        private val yEnd = LongArrayList()

        fun add(box: Int, xLo: Long, xHi: Long, yLo: Long, yHi: Long) {
            boxes.add(box)
            xStart.add(xLo)
            xEnd.add(xHi)
            yStart.add(yLo)
            yEnd.add(yHi)
        }

        fun cite(from: Long, to: Long, low: Long, high: Long, citeBox: (Int) -> Unit) {
            val order = argsortBy(boxes.size) { a, b ->
                state.finiteWork.check()
                yStart[a].compareTo(yStart[b])
            }
            val selected = BooleanArray(boxes.size)
            var column = from
            while (true) {
                val end = coverColumn(column, low, high, order, selected)
                if (end >= to) break
                column = end + 1L
            }
            for (i in selected.indices) {
                state.finiteWork.check()
                if (selected[i]) citeBox(boxes[i])
            }
        }

        private fun coverColumn(column: Long, low: Long, high: Long, order: IntArray, selected: BooleanArray): Long {
            var row = low
            var next = 0
            var end = Long.MAX_VALUE
            while (true) {
                var best = -1
                while (next < order.size && yStart[order[next]] <= row) {
                    state.finiteWork.check()
                    val candidate = order[next++]
                    if (column !in xStart[candidate]..xEnd[candidate] || yEnd[candidate] < row) continue
                    if (best < 0 || yEnd[candidate] > yEnd[best] ||
                        (yEnd[candidate] == yEnd[best] && xEnd[candidate] > xEnd[best])
                    ) best = candidate
                }
                check(best >= 0)
                selected[best] = true
                end = minOf(end, xEnd[best])
                if (yEnd[best] >= high) return end
                row = yEnd[best] + 1L
            }
        }
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.propagatorFailures[this]?.let { return it }
        if (!varSize) pairConflictReason(state)?.let { return it }
        return collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        if (n < 2) return true
        // Forced overlap can survive without a compulsory part. Empty strict boxes also require separation.
        if (varSize || hasDegenerateFixedSize) {
            pairConflictReason(state)?.let {
                state.propagatorFailures[this] = it
                return false
            }
        }
        return Sweep(state, xAxis = true).run() && Sweep(state, xAxis = false).run()
    }

    // Each obstacle forbids a rectangle in the target's origin space. The orthogonal intervals
    // active at a column are constant between entries and exits of these forbidden rectangles.
    private inner class Sweep(val state: PropagationState, val xAxis: Boolean) {
        private val primary = if (xAxis) x else y
        private val orthogonal = if (xAxis) y else x
        private val pos = primary.origins
        private val opos = orthogonal.origins
        private val entries = LongArrayList()
        private val ends = LongArrayList()
        private val orthogonalStarts = LongArrayList()
        private val orthogonalEnds = LongArrayList()
        private val starts = LongArrayList()

        private fun now() = Region(state, state.undo.size, state.currentLevel, xAxis)

        private fun failStuck(i: Int): Boolean {
            state.propagatorFailures[this@DiffnPropagator] = now().apply { stuck(i) }.literals()
            return false
        }

        // An origin move, recorded for [explain]; it rests on the compulsory parts that blocked the skipped columns.
        private fun movedReason(i: Int, lower: Boolean, bound: Long): IntArray? {
            if (state.currentLevel == 0) return null
            if (!state.undoLogging) return now().apply { moved(i, lower, bound) }.literals()
            val payload =
                intArrayOf(if (xAxis) 0 else 1, i, if (lower) 1 else 0, (bound ushr 32).toInt(), bound.toInt())
            return state.lazyReason(payload)
        }

        private fun failMove(i: Int, lower: Boolean, bound: Long): Boolean {
            state.propagatorFailures[this@DiffnPropagator] = now().apply {
                moved(i, lower, bound)
                ownDomain(pos[i])
            }.literals()
            return false
        }

        fun run(): Boolean {
            for (i in 0 until n) {
                state.finiteWork.check()
                val width = primary.minimum(state, i)
                val height = orthogonal.minimum(state, i)
                if (width <= 0L || height <= 0L) continue
                if (!filter(i, width, height)) return false
            }
            return true
        }

        @Suppress("ReturnCount")
        private fun filter(i: Int, width: Long, height: Long): Boolean {
            val p = state.intDomains[pos[i]]
            val o = state.intDomains[opos[i]]
            val pMin = p.min
            val pMax = p.max
            collect(i, width, height)
            if (entries.isEmpty()) return true
            val order = argsortBy(entries.size) { a, b -> orthogonalStarts[a].compareTo(orthogonalStarts[b]) }
            if (pMin == pMax) return feasibleColumn(pMin, o.min, o.max, order) || failStuck(i)

            starts.sort()
            var first = 0
            while (first < starts.size && !feasibleColumn(starts[first], o.min, o.max, order)) first++
            if (first == starts.size) return failStuck(i)
            var last = starts.size - 1
            while (last > first && !feasibleColumn(starts[last], o.min, o.max, order)) last--
            val newMin = starts[first]
            val newMax = if (last + 1 < starts.size) starts[last + 1] - 1L else pMax

            // Compute both ends before publishing a move: the origin may also be another box's dimension.
            if (newMin > pMin && !state.tightenIntMin(pos[i], newMin, movedReason(i, true, newMin))) {
                return failMove(i, true, newMin)
            }
            if (newMax < pMax && !state.tightenIntMax(pos[i], newMax, movedReason(i, false, newMax))) {
                return failMove(i, false, newMax)
            }
            return true
        }

        private fun collect(i: Int, width: Long, height: Long) {
            entries.clear()
            ends.clear()
            orthogonalStarts.clear()
            orthogonalEnds.clear()
            starts.clear()
            val p = state.intDomains[pos[i]]
            val o = state.intDomains[opos[i]]
            starts.add(p.min)
            for (j in 0 until n) {
                state.finiteWork.check()
                if (j == i) continue
                val w = primary.minimum(state, j)
                val h = orthogonal.minimum(state, j)
                if (w <= 0L || h <= 0L) continue
                val pc = state.intDomains[pos[j]]
                val pEnd = lastCell(pc.min, w)
                if (pc.max > pEnd || pEnd < p.min) continue
                val pEntry = firstBlockedOrigin(pc.max, width)
                if (pEntry > p.max) continue
                val oc = state.intDomains[opos[j]]
                val oEnd = lastCell(oc.min, h)
                if (oc.max > oEnd || oEnd < o.min) continue
                val oEntry = firstBlockedOrigin(oc.max, height)
                if (oEntry > o.max) continue

                entries.add(pEntry)
                ends.add(pEnd)
                orthogonalStarts.add(oEntry)
                orthogonalEnds.add(oEnd)
                if (pEntry > p.min) starts.add(pEntry)
                if (pEnd < p.max) starts.add(pEnd + 1L)
            }
        }

        private fun feasibleColumn(column: Long, oMin: Long, oMax: Long, order: IntArray): Boolean {
            var cursor = oMin
            for (idx in order) {
                state.finiteWork.check()
                if (column < entries[idx] || column > ends[idx] || orthogonalEnds[idx] < cursor) continue
                if (orthogonalStarts[idx] > cursor) return true
                if (orthogonalEnds[idx] >= oMax) return false
                cursor = orthogonalEnds[idx] + 1L
            }
            return true
        }
    }

    private fun pairConflictReason(state: PropagationState): IntArray? {
        for (i in 0 until n) {
            state.finiteWork.check()
            val wI = x.minimum(state, i)
            val hI = y.minimum(state, i)
            if (nonStrict && (x.canVanish(state, i, wI) || y.canVanish(state, i, hI))) continue
            for (j in i + 1 until n) {
                state.finiteWork.check()
                val wJ = x.minimum(state, j)
                val hJ = y.minimum(state, j)
                if (nonStrict && (x.canVanish(state, j, wJ) || y.canVanish(state, j, hJ))) continue
                if (!forcedOverlap(state, x, i, j, wI, wJ) || !forcedOverlap(state, y, i, j, hI, hJ)) continue
                return Region(state, state.undo.size, state.currentLevel, xAxis = true)
                    .apply { pair(i, j) }.literals()
            }
        }
        return null
    }

    @Suppress("LongParameterList")
    private fun forcedOverlap(state: PropagationState, axis: Axis, i: Int, j: Int, sizeI: Long, sizeJ: Long): Boolean {
        val a = state.intDomains[axis.origins[i]]
        val b = state.intDomains[axis.origins[j]]
        return beforeDiffnEnd(a.max, b.min, sizeJ) && beforeDiffnEnd(b.max, a.min, sizeI)
    }

    private fun lastCell(origin: Long, size: Long): Long = saturatedAdd(origin, size - 1L)

    private fun firstBlockedOrigin(firstCell: Long, size: Long): Long = saturatedAdd(firstCell, 1L - size)
}
