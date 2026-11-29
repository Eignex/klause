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
import com.eignex.util.numbers.saturatedSub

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
    private val coupledOrigins = if (varSize) findCoupledOrigins() else IntArray(0)
    private val hasDegenerateFixedSize = !varSize &&
        (widths.any { it < 0L || (!nonStrict && it == 0L) } || heights.any { it < 0L || (!nonStrict && it == 0L) })

    private class Axis(val origins: IntArray, val sizes: LongArray, val sizeVars: IntArray?) {
        fun minimum(state: PropagationState, i: Int): Long =
            if (sizeVars == null) sizes[i] else state.intDomains[sizeVars[i]].min

        // An interval spanning zero is enough to withhold a non-strict pair conflict.
        fun canVanish(state: PropagationState, i: Int, min: Long): Boolean =
            min == 0L || (min < 0L && sizeVars != null && state.intDomains[sizeVars[i]].max >= 0L)
    }

    private fun findCoupledOrigins(): IntArray {
        val axes = arrayOf(x, y)
        val origins = IntHashSet()
        val coupled = IntHashSet()
        for (axis in axes) {
            for (origin in axis.origins) if (!origins.add(origin)) coupled.add(origin)
        }
        for (axis in axes) {
            val sizes = axis.sizeVars ?: continue
            for (i in sizes.indices) {
                if (sizes[i] != axis.origins[i] && sizes[i] in origins) coupled.add(sizes[i])
            }
        }
        return coupled.toIntArray()
    }

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        Region(state, atTrail, atLevel, payload[0] != 1).apply {
            if (payload[0] == PAIR_REASON) {
                pair(payload[1], payload[2])
            } else {
                val bound = (payload[3].toLong() shl 32) or (payload[4].toLong() and 0xFFFFFFFFL)
                moved(payload[1], lower = payload[2] == 1, bound = bound)
            }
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
        // orthogonal origin it has, meets the compulsory part of another rectangle. Cite those parts that meet
        // the region it would sweep, and [i]'s orthogonal range.
        fun blocked(i: Int, from: Long, to: Long) {
            val width = least(primary, i)
            val height = least(orthogonal, i)
            val pHi = lastCell(to, width)
            val oLo = lo(opos[i])
            val oHi = lastCell(hi(opos[i]), height)
            ge(opos[i], oLo)
            le(opos[i], hi(opos[i]))
            citeSize(primary, i, width)
            citeSize(orthogonal, i, height)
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
                if (cpHi < from || cpLo > pHi || coHi < oLo || coLo > oHi) continue
                le(pos[j], cpLo)
                ge(pos[j], lo(pos[j]))
                le(opos[j], coLo)
                ge(opos[j], lo(opos[j]))
                citeSize(primary, j, w)
                citeSize(orthogonal, j, h)
            }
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
            // Coupled movable origins can make several forced orders form a positive cycle and crawl the domains.
            val filterOrigins = varSize && coupledOrigins.all { state.intDomains[it].isFixed }
            pairConflictReason(state, filterOrigins)?.let {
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
                val pEntry = saturatedAdd(pc.max, 1L - width)
                if (pEntry > p.max) continue
                val oc = state.intDomains[opos[j]]
                val oEnd = lastCell(oc.min, h)
                if (oc.max > oEnd || oEnd < o.min) continue
                val oEntry = saturatedAdd(oc.max, 1L - height)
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

    private fun pairConflictReason(state: PropagationState, filterOrigins: Boolean = false): IntArray? {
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
                val xOptions = separationOptions(state, x, i, j, wI, wJ)
                if (!filterOrigins && xOptions != 0) continue
                val yOptions = separationOptions(state, y, i, j, hI, hJ)
                if (xOptions == 0 && yOptions == 0) return pairReason(state, i, j)
                if (filterOrigins && !filterSeparation(state, i, j, xOptions, yOptions)) {
                    return pairReason(state, i, j)
                }
            }
        }
        return null
    }

    private fun pairReason(state: PropagationState, i: Int, j: Int): IntArray =
        Region(state, state.undo.size, state.currentLevel, xAxis = true).apply { pair(i, j) }.literals()

    @Suppress("LongParameterList")
    private fun separationOptions(state: PropagationState, axis: Axis, i: Int, j: Int, sizeI: Long, sizeJ: Long): Int {
        val firstBeforeSecond = canSeparate(state, axis, i, j, sizeI)
        val secondBeforeFirst = canSeparate(state, axis, j, i, sizeJ)
        return (if (firstBeforeSecond) 1 else 0) + (if (secondBeforeFirst) 2 else 0)
    }

    private fun canSeparate(state: PropagationState, axis: Axis, from: Int, to: Int, size: Long): Boolean {
        val fromVar = axis.origins[from]
        val toVar = axis.origins[to]
        val fromMin = state.intDomains[fromVar].min
        // Equal terms cancel algebraically without waiting for bound propagation to expose a contradiction.
        return when {
            fromVar == toVar -> size <= 0L
            axis.sizeVars?.get(from) == toVar -> fromMin <= 0L
            else -> !beforeDiffnEnd(state.intDomains[toVar].max, fromMin, size)
        }
    }

    // A single viable direction makes separation a precedence, even when neither box has a compulsory part.
    private fun filterSeparation(state: PropagationState, i: Int, j: Int, xOptions: Int, yOptions: Int): Boolean {
        if (xOptions != 0 && yOptions != 0) return true
        val options = xOptions + yOptions
        if (options == 3) return true
        val axis = if (xOptions != 0) x else y
        val from = if (options == 1) i else j
        val to = if (options == 1) j else i
        val fromVar = axis.origins[from]
        val toVar = axis.origins[to]
        if (fromVar == toVar) return true
        val sizeVar = axis.sizeVars?.get(from)
        val size = axis.minimum(state, from)
        val rightMin = if (sizeVar == toVar) Long.MIN_VALUE else {
            saturatedAdd(state.intDomains[fromVar].min, size)
        }
        val toMax = state.intDomains[toVar].max
        val leftMax = when {
            sizeVar == toVar -> 0L
            sizeVar == fromVar -> toMax.floorDiv(2L)
            else -> saturatedSub(toMax, size)
        }

        fun reason(): IntArray? = when {
            state.currentLevel == 0 -> null
            state.undoLogging -> state.lazyReason(intArrayOf(PAIR_REASON, i, j))
            else -> pairReason(state, i, j)
        }
        return (rightMin <= state.intDomains[toVar].min || state.tightenIntMin(toVar, rightMin, reason())) &&
            (leftMax >= state.intDomains[fromVar].max || state.tightenIntMax(fromVar, leftMax, reason()))
    }

    private fun lastCell(origin: Long, size: Long): Long = saturatedAdd(origin, size - 1L)

    private companion object {
        const val PAIR_REASON = 2
    }
}
