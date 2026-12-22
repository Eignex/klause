package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.scheduling.internals.schedulingSort
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.CrossFactorPropagator
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEndBounds
import com.eignex.klause.propagation.DiffnEnds
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.boundAt
import com.eignex.klause.propagation.boundEstablishmentLevel
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.collectLevelsForVars
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.liftableAt
import com.eignex.klause.propagation.seedConflictFactor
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
    affineEnds: DiffnEnds?,
) : CrossFactorPropagator {

    private val x = Axis(xs, widths, widthVars, affineEnds?.x)
    private val y = Axis(ys, heights, heightVars, affineEnds?.y)
    private val coupledOrigins = if (varSize) findCoupledOrigins() else IntArray(0)
    private val hasDegenerateFixedSize = !varSize &&
        (widths.any { it < 0L || (!nonStrict && it == 0L) } || heights.any { it < 0L || (!nonStrict && it == 0L) })

    private class Axis(
        val origins: IntArray,
        val sizes: LongArray,
        val sizeVars: IntArray?,
        private val ends: Array<DiffnEndBounds?>?,
    ) {
        fun minimum(state: PropagationState, i: Int): Long =
            if (sizeVars == null) sizes[i] else state.intDomains[sizeVars[i]].min

        fun linkedEndVariable(i: Int): Int? = ends?.get(i)?.linked?.variable

        val hasEndBounds: Boolean get() = ends != null

        inline fun affineEnd(state: PropagationState, i: Int, lower: (Int) -> Long): DiffnEnd? =
            if (state.incremental) null else ends?.get(i)?.strongest(lower)

        // An interval spanning zero is enough to withhold a non-strict pair conflict.
        fun canVanish(state: PropagationState, i: Int, min: Long): Boolean =
            min == 0L || (min < 0L && sizeVars != null && state.intDomains[sizeVars[i]].max >= 0L)
    }

    fun forEachLinkedEnd(visit: (variable: Int, box: Int) -> Unit) {
        if (n < 2 || (!x.hasEndBounds && !y.hasEndBounds)) return
        for (i in 0 until n) {
            x.linkedEndVariable(i)?.let { visit(it, i) }
            y.linkedEndVariable(i)?.let { visit(it, i) }
        }
    }

    fun hasPositiveArea(state: PropagationState, box: Int): Boolean =
        x.minimum(state, box) > 0 && y.minimum(state, box) > 0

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

    override val premiseIntVars: IntArray = if (affineEnds == null) intVars else IntHashSet().apply {
        for (v in intVars) add(v)
        for (bounds in affineEnds.x) bounds?.linked?.let { add(it.variable) }
        for (bounds in affineEnds.y) bounds?.linked?.let { add(it.variable) }
    }.toIntArray()

    override val premiseFactors: IntArray = if (affineEnds == null) IntArray(0) else IntHashSet().apply {
        fun addProof(link: DiffnEnd?) {
            if (link == null) return
            add(link.sumFactor)
            if (link.offsetFactor >= 0) add(link.offsetFactor)
        }
        for (axis in arrayOf(affineEnds.x, affineEnds.y)) {
            for (bounds in axis) {
                addProof(bounds?.linked)
                addProof(bounds?.floor)
            }
        }
    }.toIntArray()

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(premiseIntVars)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        Region(state, atTrail, atLevel, payload[0] and 1 == 0, payload[0] and EXPANDED != 0).apply {
            val bound = (payload[3].toLong() shl 32) or (payload[4].toLong() and 0xFFFFFFFFL)
            moved(payload[1], lower = payload[2] == 1, bound = bound)
        }.literals()

    // Rectangle origins and compulsory parts as of `atTrail` along one axis (`xAxis` primary), with the literals a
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
        private fun affineEnd(axis: Axis, i: Int): DiffnEnd? = axis.affineEnd(state, i) { lo(it) }
        private fun endCell(end: DiffnEnd): Long = end.cell { lo(it) }

        private fun citeEnd(end: DiffnEnd) {
            if (end.variable >= 0) ge(end.variable, lo(end.variable))
        }

        private fun citeSize(axis: Axis, i: Int, minimum: Long) {
            val v = axis.sizeVars?.get(i) ?: return
            ge(v, minimum)
            if (nonStrict && minimum < 0L) le(v, hi(v))
        }

        // The other rectangles' forbidden origin intervals cover every placement of `i` in the columns `from..to`.
        // `citeFrom` and `citeTo` name the ends of that range which rest on `i`'s own bounds. Every bound is cited only
        // as far as the cover needs it: an exact position would be refuted alone, and search would then step through
        // its neighbours one conflict at a time.
        fun blocked(i: Int, from: Long, to: Long, citeFrom: Boolean, citeTo: Boolean) {
            val width = least(primary, i)
            val height = least(orthogonal, i)
            val movingPrimary = if (expanded) affineEnd(primary, i) else null
            val movingOrthogonal = if (expanded) affineEnd(orthogonal, i) else null
            val cover = obstacles(i, width, height, movingPrimary, movingOrthogonal)
            val root = state.rootDomains[pos[i]]
            val fromLevel = if (citeFrom) levelOf(pos[i], lower = true) else -1
            val toLevel = if (citeTo) levelOf(pos[i], lower = false) else -1
            val first = if (citeFrom && fromLevel >= toLevel) cover.widenDown(from, root.min, fromLevel) else from
            val last = if (citeTo && toLevel > fromLevel) cover.widenUp(to, root.max, toLevel) else to
            if (citeFrom) ge(pos[i], first)
            if (citeTo) le(pos[i], last)
            cover.retain(first, last)
            val oFrom = cover.reach(lower = true, levelOf(opos[i], lower = true))
            val oTo = cover.reach(lower = false, levelOf(opos[i], lower = false))
            ge(opos[i], oFrom)
            le(opos[i], oTo)
            cover.narrow(oFrom, oTo) { k, columns, first ->
                sideRank(if (columns) primary else orthogonal, cover.box[k], first)
            }
            val pSize = neededSize(primary, i, width, movingPrimary, cover.box, cover.pFrom, cover.pEntry)
            val qSize = neededSize(orthogonal, i, height, movingOrthogonal, cover.box, cover.qFrom, cover.qEntry)
            citeSize(primary, i, pSize)
            citeSize(orthogonal, i, qSize)
            for (k in 0 until cover.size) {
                val j = cover.box[k]
                citeEntry(primary, j, width, pSize, cover.pFrom[k], cover.pEntry[k], movingPrimary)
                citeEntry(orthogonal, j, height, qSize, cover.qFrom[k], cover.qEntry[k], movingOrthogonal)
                citeReach(primary, j, cover.pTo[k])
                citeReach(orthogonal, j, cover.qTo[k])
            }
        }

        // How recently a bound was set, among those a reason may cite below their value. A looser citation of any other
        // gains nothing: the root already guarantees it, or analysis resolves it at its full strength.
        private fun slackRank(v: Int, lower: Boolean): Int {
            val bound = if (lower) lo(v) else hi(v)
            val root = state.rootDomains[v]
            return when {
                bound == (if (lower) root.min else root.max) -> ROOT_BOUND
                state.liftableAt(v, lower, bound, atLevel) -> levelOf(v, lower)
                else -> 0
            }
        }

        private fun sizeRank(axis: Axis, j: Int): Int =
            axis.sizeVars?.let { slackRank(it[j], lower = true) } ?: ROOT_BOUND

        private fun sideRank(axis: Axis, j: Int, first: Boolean): Int {
            val origin = axis.origins[j]
            if (first) return slackRank(origin, lower = false)
            return maxOf(slackRank(origin, lower = true), sizeRank(axis, j))
        }

        // The size box `i` needs for every obstacle to forbid its share, when that size was set after their bounds.
        @Suppress("LongParameterList")
        private fun neededSize(axis: Axis, i: Int, size: Long, moving: DiffnEnd?, obstacles: IntArrayList,
            from: LongArray, entry: LongArrayList): Long {
            val rank = sizeRank(axis, i)
            var need = 1L
            for (k in 0 until obstacles.size) {
                val origin = axis.origins[obstacles[k]]
                if (slackRank(origin, lower = false) >= rank) return size
                val latest = hi(origin)
                if (usesMovingEnd(moving, from[k], entry[k], latest, size)) continue
                need = maxOf(need, latest - from[k] + 1L)
            }
            return minOf(need, size)
        }

        private fun usesMovingEnd(moving: DiffnEnd?, from: Long, entry: Long, latest: Long, size: Long): Boolean =
            moving != null && entry == Long.MIN_VALUE && from < firstBlockedOrigin(latest, size)

        private fun obstacles(i: Int, width: Long, height: Long, movingPrimary: DiffnEnd?, movingOrthogonal: DiffnEnd?):
            DiffnCover {
            val oLo = lo(opos[i])
            val oHi = hi(opos[i])
            val movingPEnd = movingPrimary?.let { endCell(it) } ?: Long.MIN_VALUE
            val movingOEnd = movingOrthogonal?.let { endCell(it) } ?: Long.MIN_VALUE
            val cover = DiffnCover(oLo, oHi) { state.finiteWork.check() }
            for (j in 0 until n) {
                state.finiteWork.check()
                if (j == i) continue
                val w = least(primary, j)
                val h = least(orthogonal, j)
                if (w <= 0L || h <= 0L) continue
                val pHi = hi(pos[j])
                val qHi = hi(opos[j])
                val pEnd = endOf(primary, j, w)
                val qEnd = endOf(orthogonal, j, h)
                if (!expanded && (pHi > pEnd || qHi > qEnd)) continue
                val pEntry = if (movingPrimary != null && movingPEnd >= pHi) Long.MIN_VALUE
                else firstBlockedOrigin(pHi, width)
                val qEntry = if (movingOrthogonal != null && movingOEnd >= qHi) Long.MIN_VALUE
                else firstBlockedOrigin(qHi, height)
                if (pEntry > pEnd || qEnd < oLo || qEntry > minOf(oHi, qEnd)) continue
                cover.add(j, pEntry, pEnd, qEntry, qEnd, obstacleLevel(j))
            }
            return cover
        }

        private fun endOf(axis: Axis, j: Int, size: Long): Long {
            val bySize = lastCell(lo(axis.origins[j]), size)
            return affineEnd(axis, j)?.let { maxOf(bySize, endCell(it)) } ?: bySize
        }

        private fun obstacleLevel(j: Int): Int = maxOf(
            maxOf(levelOf(pos[j], lower = true), levelOf(pos[j], lower = false)),
            maxOf(levelOf(opos[j], lower = true), levelOf(opos[j], lower = false)),
        )

        // Obstacle `j` starts early enough for a box of `needed` cells to run into it from the origin `from` on.
        @Suppress("LongParameterList")
        private fun citeEntry(axis: Axis, j: Int, size: Long, needed: Long, from: Long, entry: Long,
            moving: DiffnEnd?) {
            val origin = axis.origins[j]
            val latest = hi(origin)
            if (usesMovingEnd(moving, from, entry, latest, size)) {
                le(origin, latest)
                citeEnd(checkNotNull(moving))
            } else {
                le(origin, maxOf(latest, lastCell(from, needed)))
            }
        }

        // The last cell of `j` is `to` or later. The slack goes to whichever of its origin and size was set last.
        private fun citeReach(axis: Axis, j: Int, to: Long) {
            val origin = axis.origins[j]
            val earliest = lo(origin)
            val size = least(axis, j)
            val link = affineEnd(axis, j)
            if (link != null && to > lastCell(earliest, size)) {
                citeEnd(link)
                citeSize(axis, j, minOf(1L, size))
            } else if (sizeRank(axis, j) > slackRank(origin, lower = true)) {
                ge(origin, earliest)
                citeSize(axis, j, (to - earliest + 1L).coerceIn(minOf(1L, size), size))
            } else {
                ge(origin, minOf(earliest, firstBlockedOrigin(to, size)))
                citeSize(axis, j, size)
            }
        }

        private fun levelOf(v: Int, lower: Boolean): Int =
            state.boundEstablishmentLevel(v, if (lower) lo(v) else hi(v), lower) ?: 0

        // `i`'s origin moved to `bound` (`lower`) past columns it could not take.
        fun moved(i: Int, lower: Boolean, bound: Long) {
            if (lower) blocked(i, lo(pos[i]), bound - 1, citeFrom = true, citeTo = false)
            else blocked(i, bound + 1, hi(pos[i]), citeFrom = false, citeTo = true)
        }

        // `i` has no column left: every column of its range is blocked.
        fun stuck(i: Int) = blocked(i, lo(pos[i]), hi(pos[i]), citeFrom = true, citeTo = true)

        fun ownDomain(v: Int) {
            ge(v, lo(v))
            le(v, hi(v))
        }

        private fun pair(i: Int, j: Int) {
            citeBox(i)
            citeBox(j)
        }

        // `i` and `j` overlap on both axes: on each, neither can end before the other starts.
        fun overlap(i: Int, j: Int) {
            for (axis in arrayOf(x, y)) {
                startsBeforeEnd(axis, i, j)
                startsBeforeEnd(axis, j, i)
            }
        }

        // Box `a` starts no later than the last cell of `b`. The slack goes to the bound set last.
        private fun startsBeforeEnd(axis: Axis, a: Int, b: Int) {
            val start = axis.origins[a]
            val latest = hi(start)
            if (slackRank(start, lower = false) >= sideRank(axis, b, first = false)) {
                val size = least(axis, b)
                val earliest = lo(axis.origins[b])
                le(start, maxOf(latest, lastCell(earliest, size)))
                ge(axis.origins[b], earliest)
                citeSize(axis, b, size)
            } else {
                le(start, latest)
                citeReach(axis, b, latest)
            }
        }

        fun order(earlier: Int, later: Int) {
            pair(earlier, later)
            citeEndExcludingOrder(primary, later, earlier)
            citeEndExcludingOrder(orthogonal, earlier, later)
            citeEndExcludingOrder(orthogonal, later, earlier)
        }

        private fun citeEndExcludingOrder(axis: Axis, before: Int, after: Int) {
            val size = least(axis, before)
            if (beforeDiffnEnd(hi(axis.origins[after]), lo(axis.origins[before]), size)) return
            citeEnd(checkNotNull(affineEnd(axis, before)))
        }

        private fun citeBox(i: Int) {
            ownDomain(x.origins[i])
            ownDomain(y.origins[i])
            citeSize(x, i, least(x, i))
            citeSize(y, i, least(y, i))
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
            Sweep(state, factorId, xAxis = false, expanded).run()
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

        // An origin move, recorded for `explain`; it rests on the compulsory parts that blocked the skipped columns.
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
            val order = state.schedulingSort(entries.size).sort(entries.size) { a, b ->
                orthogonalStarts[a].compareTo(orthogonalStarts[b])
            }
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
            val movingPrimary = if (expanded) liveAffineEnd(primary, i) else null
            val movingOrthogonal = if (expanded) liveAffineEnd(orthogonal, i) else null
            val movingPEnd = movingPrimary?.let { linkedEndCell(it) } ?: Long.MIN_VALUE
            val movingOEnd = movingOrthogonal?.let { linkedEndCell(it) } ?: Long.MIN_VALUE
            starts.add(p.min)
            for (j in 0 until n) {
                state.finiteWork.check()
                if (j == i) continue
                val w = primary.minimum(state, j)
                val h = orthogonal.minimum(state, j)
                if (w <= 0L || h <= 0L) continue
                val pc = state.intDomains[pos[j]]
                val pEnd = endCell(primary, j, pc.min, w)
                if (pEnd < p.min || (!expanded && pc.max > pEnd)) continue
                val pEntry = if (movingPrimary != null && movingPEnd >= pc.max) Long.MIN_VALUE
                else firstBlockedOrigin(pc.max, width)
                if (pEntry > minOf(p.max, pEnd)) continue
                val oc = state.intDomains[opos[j]]
                val oEnd = endCell(orthogonal, j, oc.min, h)
                if (oEnd < o.min || (!expanded && oc.max > oEnd)) continue
                val oEntry = if (movingOrthogonal != null && movingOEnd >= oc.max) Long.MIN_VALUE
                else firstBlockedOrigin(oc.max, height)
                if (oEntry > minOf(o.max, oEnd)) continue

                entries.add(pEntry)
                ends.add(pEnd)
                orthogonalStarts.add(oEntry)
                orthogonalEnds.add(oEnd)
                if (pEntry > p.min) starts.add(pEntry)
                if (pEnd < p.max) starts.add(pEnd + 1L)
            }
        }

        private fun endCell(axis: Axis, i: Int, origin: Long, size: Long): Long {
            val bySize = lastCell(origin, size)
            val link = liveAffineEnd(axis, i) ?: return bySize
            return maxOf(bySize, linkedEndCell(link))
        }

        private fun linkedEndCell(link: DiffnEnd): Long =
            link.cell { state.intDomains[it].min }

        private fun liveAffineEnd(axis: Axis, i: Int): DiffnEnd? =
            axis.affineEnd(state, i) { state.intDomains[it].min }

        private fun feasibleColumn(column: Long, oMin: Long, oMax: Long, order: IntArray): Boolean {
            var cursor = oMin
            for (position in 0 until entries.size) {
                val idx = order[position]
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
                findOrderCycle(state, xAxis, earlier, later)?.let { return it }
            }
        }
        return null
    }

    private fun followsDiffnBound(
        state: PropagationState,
        axis: Axis,
        earlier: Int,
        later: Int,
        lower: Boolean,
    ): Boolean {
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
        return excludesOrder(state, primary, later, earlier, after) &&
            excludesOrder(state, orthogonal, earlier, later, beforeOrthogonal) &&
            excludesOrder(state, orthogonal, later, earlier, afterOrthogonal)
    }

    private fun excludesOrder(state: PropagationState, axis: Axis, before: Int, after: Int, size: Long): Boolean {
        val latest = state.intDomains[axis.origins[after]].max
        if (beforeDiffnEnd(latest, state.intDomains[axis.origins[before]].min, size)) return true
        val end = axis.affineEnd(state, before) { state.intDomains[it].min } ?: return false
        return end.cell { state.intDomains[it].min } >= latest
    }

    private fun findOrderCycle(state: PropagationState, xAxis: Boolean, earlier: Int, later: Int): IntArray? {
        val axis = if (xAxis) x else y
        val path = OrderPath(state, axis.origins[earlier], axis.origins[later]).find() ?: return null
        val out = IntHashSet()
        for (lit in path.literals) {
            state.checkFiniteWork()
            out.add(lit)
        }
        for (lit in snapshot(state, xAxis).apply { order(earlier, later) }.literals()) {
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

    private fun snapshot(state: PropagationState, xAxis: Boolean = true) =
        Region(state, state.undo.size, maxOf(state.currentLevel, state.numDecisions), xAxis)

    private class OrderWitness(val literals: IntArray, val factors: IntArray)

    // This search sees one immutable domain snapshot. Only references on the witnessing path need reasons.
    private class OrderPath(private val state: PropagationState, private val goal: Int, start: Int) {
        private val reached = IntHashSet()
        private val origins = IntArrayList()
        private val parentIndices = IntArrayList()
        private val factors = IntArrayList()
        private val earlier = IntArrayList()
        private val later = IntArrayList()
        private val xAxes = IntArrayList()

        init {
            add(start, -1, -1, -1, -1, xAxis = true)
        }

        private fun add(origin: Int, parent: Int, factor: Int, before: Int, after: Int, xAxis: Boolean) {
            if (!reached.add(origin)) return
            origins.add(origin)
            parentIndices.add(parent)
            factors.add(factor)
            earlier.add(before)
            later.add(after)
            xAxes.add(if (xAxis) 1 else 0)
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
                        add(to, next, fid, before, after, xAxis = true)
                    }
                    diffn.followOrders(state, origin, xAxis = false) { to, before, after ->
                        add(to, next, fid, before, after, xAxis = false)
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
                val support = diffn.snapshot(state, xAxes[node] != 0).apply {
                    order(earlier[node], later[node])
                }.literals()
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
                    .apply { overlap(i, j) }.literals()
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
        const val ROOT_BOUND = -1
        val LOWER_FIRST = booleanArrayOf(true, false)
    }
}
