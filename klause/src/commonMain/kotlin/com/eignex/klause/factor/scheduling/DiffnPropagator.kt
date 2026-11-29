package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundAt
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.collectLevelsForVars
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.seedConflictFactor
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
        Region(state, atTrail, atLevel, payload[0] and 1 == 0, payload[0] and EXPANDED != 0).apply {
            val bound = (payload[3].toLong() shl 32) or (payload[4].toLong() and 0xFFFFFFFFL)
            moved(payload[1], lower = payload[2] == 1, bound = bound)
        }.literals()

    // Rectangle origins and compulsory parts as of [atTrail] along one axis ([xAxis] primary), with the literals a
    // reason over them collects.
    private inner class Region(
        val state: PropagationState,
        val atTrail: Int,
        val atLevel: Int,
        xAxis: Boolean,
        private val expanded: Boolean = false,
    ) {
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

        // The other rectangles' forbidden origin intervals cover every placement in the rejected columns.
        fun blocked(i: Int, from: Long, to: Long) {
            val width = least(primary, i)
            val height = least(orthogonal, i)
            val oLo = lo(opos[i])
            val oHi = hi(opos[i])
            ge(opos[i], oLo)
            le(opos[i], oHi)
            citeSize(primary, i, width)
            citeSize(orthogonal, i, height)
            for (j in 0 until n) {
                state.finiteWork.check()
                if (j == i) continue
                val w = least(primary, j)
                val h = least(orthogonal, j)
                if (w <= 0L || h <= 0L) continue
                val pLo = lo(pos[j])
                val pHi = hi(pos[j])
                val qLo = lo(opos[j])
                val qHi = hi(opos[j])
                val pEnd = lastCell(pLo, w)
                val qEnd = lastCell(qLo, h)
                if (!expanded && (pHi > pEnd || qHi > qEnd)) continue
                if (pEnd < from || firstBlockedOrigin(pHi, width) > minOf(to, pEnd)) continue
                if (qEnd < oLo || firstBlockedOrigin(qHi, height) > minOf(oHi, qEnd)) continue
                le(pos[j], pHi)
                ge(pos[j], pLo)
                le(opos[j], qHi)
                ge(opos[j], qLo)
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

        fun projectedLoad(i: Int, lower: Boolean, exhausted: Boolean, obstacles: IntHashSet) {
            if (lower || exhausted) ge(pos[i], lo(pos[i]))
            if (!lower || exhausted) le(pos[i], hi(pos[i]))
            ownDomain(opos[i])
            citeSize(primary, i, least(primary, i))
            projectedCrossSection(i, obstacles)
        }

        fun projectedWidth(i: Int, conflict: Boolean, obstacles: IntHashSet) {
            ownDomain(pos[i])
            ownDomain(opos[i])
            if (conflict) citeSize(primary, i, least(primary, i))
            projectedCrossSection(i, obstacles)
        }

        private fun projectedCrossSection(i: Int, obstacles: IntHashSet) {
            citeSize(orthogonal, i, least(orthogonal, i))
            for (obstacle in obstacles.toIntArray()) {
                state.checkFiniteWork()
                citeBox(obstacle)
            }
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
            pairConflictReason(state)?.let {
                state.propagatorFailures[this] = it
                return false
            }
        }
        // A shared movable origin can turn expansion into a bound crawl before the pair check sees the conflict.
        val expanded = varSize && coupledOrigins.all { state.intDomains[it].isFixed }
        return Sweep(state, factorId, xAxis = true, expanded).run() &&
            Sweep(state, factorId, xAxis = false, expanded).run() &&
            (!expanded || n < 3 ||
                (ProjectedLoad(state, factorId, xAxis = true).run() &&
                    ProjectedLoad(state, factorId, xAxis = false).run()))
    }

    private class LoadStrips {
        val first = LongArrayList()
        val last = LongArrayList()
        val low = LongArrayList()
        val high = LongArrayList()
        val demand = LongArrayList()
        val minSpan = LongArrayList()
        val count = IntArrayList()
        val size: Int get() = first.size

        @Suppress("LongParameterList")
        fun add(from: Long, to: Long, bandLow: Long, bandHigh: Long, height: ULong, shortest: ULong, members: Int) {
            first.add(from)
            last.add(to)
            low.add(bandLow)
            high.add(bandHigh)
            demand.add(height.toLong())
            minSpan.add(shortest.toLong())
            count.add(members)
        }
    }

    private class LoadWindows(val byDeadline: IntArray, val theta: CumulativeThetaTree) {
        val inserted = IntArrayList()
    }

    // Minimum rectangles crossing one compulsory strip must fit disjointly on its other axis.
    private inner class ProjectedLoad(
        private val state: PropagationState,
        private val factorId: Int,
        private val xAxis: Boolean,
    ) {
        private val primary = if (xAxis) x else y
        private val orthogonal = if (xAxis) y else x
        private val widths = LongArray(n)
        private val heights = LongArray(n)
        private val first = LongArray(n)
        private val last = LongArray(n)
        private val low = LongArray(n)
        private val high = LongArray(n)
        private val windows by lazy(LazyThreadSafetyMode.NONE) { prepareWindows() }

        fun run(): Boolean {
            val strips = strips() ?: return true
            if (strips.size == 0) return true
            for (i in 0 until n) {
                state.checkFiniteWork()
                if (heights[i] <= 0L) continue
                if (!trim(i, strips, lower = true) || !trim(i, strips, lower = false) || !limitWidth(i, strips)) {
                    return false
                }
            }
            return true
        }

        private fun strips(): LoadStrips? {
            val events = LongArrayList()
            var compulsory = 0
            for (i in 0 until n) {
                state.checkFiniteWork()
                val w = primary.minimum(state, i)
                val h = orthogonal.minimum(state, i)
                if (w <= 0L || h <= 0L) continue
                val p = state.intDomains[primary.origins[i]]
                val o = state.intDomains[orthogonal.origins[i]]
                if (o.max > Long.MAX_VALUE - (h - 1L)) continue
                widths[i] = w
                heights[i] = h
                first[i] = p.max
                last[i] = lastCell(p.min, w)
                low[i] = o.min
                high[i] = lastCell(o.max, h)
                if (first[i] > last[i]) continue
                compulsory++
                events.add(first[i])
                if (last[i] < Long.MAX_VALUE) events.add(last[i] + 1L)
            }
            if (compulsory < 2) return null
            val order = argsortBy(events.size) { a, b ->
                state.checkFiniteWork()
                events[a].compareTo(events[b])
            }
            val result = LoadStrips()
            for (event in order.indices) {
                state.checkFiniteWork()
                val from = events[order[event]]
                val to = if (event < order.lastIndex) {
                    val next = events[order[event + 1]]
                    if (from == next) continue
                    next - 1L
                } else Long.MAX_VALUE
                var bandLow = Long.MAX_VALUE
                var bandHigh = Long.MIN_VALUE
                var demand = 0uL
                var shortest = ULong.MAX_VALUE
                var count = 0
                for (i in 0 until n) {
                    state.checkFiniteWork()
                    if (!active(i, from)) continue
                    bandLow = minOf(bandLow, low[i])
                    bandHigh = maxOf(bandHigh, high[i])
                    demand = addDemand(demand, heights[i])
                    shortest = minOf(shortest, high[i].toULong() - low[i].toULong())
                    count++
                }
                if (count >= 2) result.add(from, to, bandLow, bandHigh, demand, shortest, count)
            }
            return result
        }

        private fun active(i: Int, at: Long): Boolean = heights[i] > 0L && at in first[i]..last[i]

        private fun addDemand(demand: ULong, height: Long): ULong =
            demand + minOf(ULong.MAX_VALUE - demand, height.toULong())

        private fun overloadDeadline(i: Int, strips: LoadStrips, k: Int): Long? {
            val included = active(i, strips.first[k])
            if (included && strips.count[k] < 3) return null
            val bandLow = minOf(strips.low[k], low[i])
            val bandHigh = maxOf(strips.high[k], high[i])
            val span = bandHigh.toULong() - bandLow.toULong()
            val stripDemand = strips.demand[k].toULong()
            val demand = if (included) stripDemand else addDemand(stripDemand, heights[i])
            // Subtracting one from the capacity avoids wrapping on a full Long-width band.
            if (demand - 1uL > span) return Long.MAX_VALUE
            val shortest = minOf(strips.minSpan[k].toULong(), high[i].toULong() - low[i].toULong())
            if (demand - 1uL <= shortest) return null
            return windowOverload(i, strips.first[k])
        }

        private fun prepareWindows(): LoadWindows? {
            var total = 0uL
            var earliest = Long.MAX_VALUE
            var latest = Long.MIN_VALUE
            for (i in 0 until n) {
                state.checkFiniteWork()
                if (heights[i] == 0L || high[i] == Long.MAX_VALUE) continue
                total = addDemand(total, heights[i])
                earliest = minOf(earliest, low[i])
                latest = maxOf(latest, low[i])
            }
            if (total > Long.MAX_VALUE.toULong() || total == 0uL) return null
            val energy = total.toLong()
            // The tree's sentinel must remain below real envelopes even after adding a whole subtree.
            if (latest > Long.MAX_VALUE - energy || earliest <= CumulativeThetaTree.NO_ENV + energy) return null
            val byRelease = argsortBy(n) { a, b ->
                state.checkFiniteWork()
                low[a].compareTo(low[b])
            }
            val leafOf = IntArray(n)
            for (slot in byRelease.indices) {
                state.checkFiniteWork()
                leafOf[byRelease[slot]] = slot
            }
            val byDeadline = argsortBy(n) { a, b ->
                state.checkFiniteWork()
                high[a].compareTo(high[b])
            }
            val tree = CumulativeThetaTree(n, capacity = 1L)
            tree.setLeafOrder(leafOf)
            return LoadWindows(byDeadline, tree)
        }

        // At a common primary cell, an overloaded deadline prefix is sufficient to exclude the strip.
        private fun windowOverload(target: Int, cell: Long): Long? {
            val check = windows ?: return null
            for (k in 0 until check.inserted.size) {
                state.checkFiniteWork()
                check.theta.deactivate(check.inserted[k])
            }
            check.inserted.clear()
            for (i in check.byDeadline) {
                state.checkFiniteWork()
                if (heights[i] == 0L || high[i] == Long.MAX_VALUE || (i != target && !active(i, cell))) continue
                check.theta.activate(i, low[i], heights[i])
                check.inserted.add(i)
                if (check.theta.envOfTheta() > high[i] + 1L) return high[i]
            }
            return null
        }

        private fun trim(i: Int, strips: LoadStrips, lower: Boolean): Boolean {
            val origin = primary.origins[i]
            val domain = state.intDomains[origin]
            val old = if (lower) domain.min else domain.max
            var next = old
            var exhausted = false
            var support: IntHashSet? = null
            val order = if (lower) 0 until strips.size else strips.size - 1 downTo 0
            for (k in order) {
                state.checkFiniteWork()
                val stripFirst = strips.first[k]
                val stripLast = strips.last[k]
                val from = firstBlockedOrigin(stripFirst, widths[i])
                if (if (lower) from > next else stripLast < next) break
                if (next !in from..stripLast) continue
                val deadline = overloadDeadline(i, strips, k) ?: continue
                support = collectSupport(i, stripFirst, deadline, support)
                if (if (lower) stripLast >= domain.max else from <= domain.min) {
                    exhausted = true
                    break
                }
                next = if (lower) stripLast + 1L else from - 1L
            }
            if (!exhausted && next == old) return true
            val reason = support?.let {
                Region(state, state.undo.size, state.currentLevel, xAxis).apply {
                    projectedLoad(i, lower, exhausted, it)
                }.literals()
            }
            if (exhausted) {
                state.propagatorFailures[this@DiffnPropagator] = reason ?: IntArray(0)
                return false
            }
            return if (lower) state.tightenIntMin(origin, next, reason) else state.tightenIntMax(origin, next, reason)
        }

        private fun collectSupport(i: Int, cell: Long, deadline: Long, support: IntHashSet?): IntHashSet? {
            if (state.currentLevel == 0) return null
            val selected = support ?: IntHashSet()
            for (j in 0 until n) {
                state.checkFiniteWork()
                if (j != i && high[j] <= deadline && active(j, cell)) selected.add(j)
            }
            return selected
        }

        // A positive rectangle fits only in gaps between overloaded strips. A strip at or
        // beyond the latest origin closes the scan, so no later gap can host the rectangle.
        private fun limitWidth(i: Int, strips: LoadStrips): Boolean {
            val size = primary.sizeVars?.get(i) ?: return true
            val sizeDomain = state.intDomains[size]
            val origin = state.intDomains[primary.origins[i]]
            var start = origin.min
            var room = 0L
            var support: IntHashSet? = null
            for (k in 0 until strips.size) {
                state.checkFiniteWork()
                if (strips.last[k] < start) continue
                val gap = saturatedSub(strips.first[k], start)
                if (gap >= sizeDomain.max) return true
                val deadline = overloadDeadline(i, strips, k) ?: continue
                room = maxOf(room, gap)
                support = collectSupport(i, strips.first[k], deadline, support)
                if (strips.last[k] >= origin.max) return applyWidthLimit(i, size, room, support)
                start = strips.last[k] + 1L
            }
            return true
        }

        private fun applyWidthLimit(i: Int, size: Int, bound: Long, support: IntHashSet?): Boolean {
            val conflict = bound < state.intDomains[size].min
            // A size that also acts as an origin can feed a bound back into the origin sweep.
            if (!conflict && (hasOrigin(state, size) || hasExternalOrigin(state, factorId, size))) return true
            val reason = support?.let {
                Region(state, state.undo.size, state.currentLevel, xAxis).apply {
                    projectedWidth(i, conflict, it)
                }.literals()
            }
            if (conflict) {
                state.propagatorFailures[this@DiffnPropagator] = reason ?: IntArray(0)
                return false
            }
            return state.tightenIntMax(size, bound, reason)
        }
    }

    // Each obstacle forbids a rectangle in the target's origin space. The orthogonal intervals
    // active at a column are constant between entries and exits of these forbidden rectangles.
    private inner class Sweep(
        val state: PropagationState,
        private val factorId: Int,
        val xAxis: Boolean,
        private val expanded: Boolean,
    ) {
        private val primary = if (xAxis) x else y
        private val orthogonal = if (xAxis) y else x
        private val pos = primary.origins
        private val opos = orthogonal.origins
        private val entries = LongArrayList()
        private val ends = LongArrayList()
        private val orthogonalStarts = LongArrayList()
        private val orthogonalEnds = LongArrayList()
        private val starts = LongArrayList()

        private fun now() = Region(state, state.undo.size, state.currentLevel, xAxis, expanded)

        private fun failStuck(i: Int): Boolean {
            state.propagatorFailures[this@DiffnPropagator] = now().apply { stuck(i) }.literals()
            return false
        }

        // An origin move, recorded for [explain]; it rests on the compulsory parts that blocked the skipped columns.
        private fun movedReason(i: Int, lower: Boolean, bound: Long): IntArray? {
            if (state.currentLevel == 0) return null
            if (!state.undoLogging) return now().apply { moved(i, lower, bound) }.literals()
            val flags = (if (xAxis) 0 else 1) or (if (expanded) EXPANDED else 0)
            val payload = intArrayOf(flags, i, if (lower) 1 else 0, (bound ushr 32).toInt(), bound.toInt())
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

            if (expanded && (newMin > pMin || newMax < pMax)) {
                sharedOrderConflict(state, factorId, xAxis, i, newMin > pMin, newMax < pMax)?.let {
                    state.propagatorFailures[this@DiffnPropagator] = it
                    return false
                }
            }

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
                if (pEnd < p.min || (!expanded && pc.max > pEnd)) continue
                val pEntry = firstBlockedOrigin(pc.max, width)
                if (pEntry > minOf(p.max, pEnd)) continue
                val oc = state.intDomains[opos[j]]
                val oEnd = lastCell(oc.min, h)
                if (oEnd < o.min || (!expanded && oc.max > oEnd)) continue
                val oEntry = firstBlockedOrigin(oc.max, height)
                if (oEntry > minOf(o.max, oEnd)) continue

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

    // Follow a strict order when it would tighten a bound from another Diffn bound. The next
    // use of that bound can expose a cycle without waiting for endpoint exhaustion.
    @Suppress("LongParameterList")
    private fun sharedOrderConflict(
        state: PropagationState,
        factor: Int,
        xAxis: Boolean,
        box: Int,
        movedLower: Boolean,
        movedUpper: Boolean,
    ): IntArray? {
        val axis = if (xAxis) x else y
        val changed = axis.origins[box]
        var checkedSharing = false
        for (lower in LOWER_FIRST) {
            val moved = if (lower) movedLower else movedUpper
            if (!moved) continue
            for (other in 0 until n) {
                state.checkFiniteWork()
                if (other == box) continue
                val earlier = if (lower) other else box
                val later = if (lower) box else other
                if (!followsDiffnBound(state, axis, earlier, later, lower)) continue
                if (!forcesOrder(state, xAxis, earlier, later)) continue
                if (!checkedSharing) {
                    if (!hasExternalOrigin(state, factor, changed)) return null
                    checkedSharing = true
                }
                findOrderCycle(state, axis, earlier, later)?.let { return it }
            }
        }
        return null
    }

    private fun followsDiffnBound(state: PropagationState, axis: Axis, earlier: Int, later: Int, lower: Boolean): Boolean {
        val before = axis.origins[earlier]
        val after = axis.origins[later]
        val cause = if (lower) state.intMinReason[before] else state.intMaxReason[after]
        if (cause < 0 || state.factorAt(cause) !is DiffnPropagator) return false
        val a = state.intDomains[before]
        val b = state.intDomains[after]
        val size = axis.minimum(state, earlier)
        return if (lower) beforeDiffnEnd(b.min, a.min, size) else beforeDiffnEnd(b.max, a.max, size)
    }

    private fun hasExternalOrigin(state: PropagationState, factor: Int, origin: Int): Boolean =
        state.projection.intOccurrences[origin].any {
            state.checkFiniteWork()
            if (it == factor) false
            else (state.factorAt(it) as? DiffnPropagator)?.hasOrigin(state, origin) == true
        }

    private fun hasOrigin(state: PropagationState, origin: Int): Boolean =
        hasAxisOrigin(state, x, origin) || hasAxisOrigin(state, y, origin)

    private fun hasAxisOrigin(state: PropagationState, axis: Axis, origin: Int): Boolean = axis.origins.any {
        state.checkFiniteWork()
        it == origin
    }

    private fun forcesOrder(state: PropagationState, xAxis: Boolean, earlier: Int, later: Int): Boolean {
        val primary = if (xAxis) x else y
        val orthogonal = if (xAxis) y else x
        val before = primary.minimum(state, earlier)
        val after = primary.minimum(state, later)
        val beforeOrthogonal = orthogonal.minimum(state, earlier)
        val afterOrthogonal = orthogonal.minimum(state, later)
        if (minOf(before, after, beforeOrthogonal, afterOrthogonal) <= 0L) return false
        val a = state.intDomains[primary.origins[earlier]]
        val b = state.intDomains[primary.origins[later]]
        return beforeDiffnEnd(a.max, b.min, after) &&
            forcedOverlap(state, orthogonal, earlier, later, beforeOrthogonal, afterOrthogonal)
    }

    private fun findOrderCycle(state: PropagationState, axis: Axis, earlier: Int, later: Int): IntArray? {
        val path = OrderPath(state, axis.origins[earlier], axis.origins[later]).find() ?: return null
        val out = IntHashSet()
        for (lit in path.literals) {
            state.checkFiniteWork()
            out.add(lit)
        }
        for (lit in snapshot(state).apply { pair(earlier, later) }.literals()) {
            state.checkFiniteWork()
            out.add(lit)
        }
        val reason = out.toIntArray()
        val premiseVars = IntArray(reason.size) {
            state.checkFiniteWork()
            Lit.variable(reason[it])
        }
        val levels = state.collectLevelsForVars(premiseVars, IntArray(0))
        for (fid in path.factors) state.seedConflictFactor(fid)
        state.conflictLevels = levels
        return reason
    }

    private fun snapshot(state: PropagationState) =
        Region(state, state.undo.size, maxOf(state.currentLevel, state.numDecisions), xAxis = true)

    private class OrderWitness(val literals: IntArray, val factors: IntArray)

    // This search sees one immutable domain snapshot. Only references on the witnessing path need reasons.
    private class OrderPath(private val state: PropagationState, private val goal: Int, start: Int) {
        private val reached = IntHashSet()
        private val origins = IntArrayList()
        private val parentIndices = IntArrayList()
        private val factors = IntArrayList()
        private val earlier = IntArrayList()
        private val later = IntArrayList()

        init {
            add(start, -1, -1, -1, -1)
        }

        private fun add(origin: Int, parent: Int, factor: Int, before: Int, after: Int) {
            if (!reached.add(origin)) return
            origins.add(origin)
            parentIndices.add(parent)
            factors.add(factor)
            earlier.add(before)
            later.add(after)
        }

        fun find(): OrderWitness? {
            var next = 0
            while (next < origins.size) {
                state.checkFiniteWork()
                val origin = origins[next]
                if (origin == goal) return reason(next)
                for (fid in state.projection.intOccurrences[origin]) {
                    state.checkFiniteWork()
                    val diffn = state.factorAt(fid) as? DiffnPropagator ?: continue
                    diffn.followOrders(state, origin, xAxis = true) { to, before, after ->
                        add(to, next, fid, before, after)
                    }
                    diffn.followOrders(state, origin, xAxis = false) { to, before, after ->
                        add(to, next, fid, before, after)
                    }
                }
                next++
            }
            return null
        }

        private fun reason(end: Int): OrderWitness {
            val literals = IntHashSet()
            val supportFactors = IntHashSet()
            var node = end
            while (parentIndices[node] >= 0) {
                state.checkFiniteWork()
                val factor = factors[node]
                supportFactors.add(factor)
                val diffn = state.factorAt(factor) as DiffnPropagator
                val support = diffn.snapshot(state).apply { pair(earlier[node], later[node]) }.literals()
                for (lit in support) {
                    state.checkFiniteWork()
                    literals.add(lit)
                }
                node = parentIndices[node]
            }
            return OrderWitness(literals.toIntArray(), supportFactors.toIntArray())
        }
    }

    private inline fun followOrders(
        state: PropagationState,
        origin: Int,
        xAxis: Boolean,
        follow: (to: Int, earlier: Int, later: Int) -> Unit,
    ) {
        val axis = if (xAxis) x else y
        for (before in 0 until n) {
            state.checkFiniteWork()
            if (axis.origins[before] != origin) continue
            for (after in 0 until n) {
                state.checkFiniteWork()
                if (before != after && forcesOrder(state, xAxis, before, after)) {
                    follow(axis.origins[after], before, after)
                }
            }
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

    private fun firstBlockedOrigin(obstacleMax: Long, size: Long): Long = saturatedAdd(obstacleMax, 1L - size)

    private companion object {
        const val EXPANDED = 2
        val LOWER_FIRST = booleanArrayOf(true, false)
    }
}
