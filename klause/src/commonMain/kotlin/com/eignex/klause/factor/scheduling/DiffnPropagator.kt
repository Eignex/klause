package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.scheduling.internals.schedulingSort
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.CrossFactorPropagator
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEndBounds
import com.eignex.klause.propagation.DiffnEnds
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundAt
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.collectLevelsForVars
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.seedConflictFactor
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.emptyIntArray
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
    private val uniqueOrigins = !varSize && hasUniqueOrigins()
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

        inline fun affineEnd(i: Int, lower: (Int) -> Long): DiffnEnd? = ends?.get(i)?.strongest(lower)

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

    private fun hasUniqueOrigins(): Boolean {
        val seen = IntHashSet(2 * n)
        for (origin in x.origins) if (!seen.add(origin)) return false
        for (origin in y.origins) if (!seen.add(origin)) return false
        return true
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
    ) : ReasonLiterals() {
        private val primary = if (xAxis) x else y
        private val orthogonal = if (xAxis) y else x
        private val pos = primary.origins
        private val opos = orthogonal.origins

        private fun lo(v: Int) = state.boundAt(v, lower = true, atTrail)
        private fun hi(v: Int) = state.boundAt(v, lower = false, atTrail)
        private fun ge(v: Int, need: Long) = add(state.boundLiteral(v, true, need, atTrail, atLevel))
        private fun le(v: Int, need: Long) = add(state.boundLiteral(v, false, need, atTrail, atLevel))
        private fun least(axis: Axis, i: Int): Long = axis.sizeVars?.let { lo(it[i]) } ?: axis.sizes[i]
        private fun affineEnd(axis: Axis, i: Int): DiffnEnd? = axis.affineEnd(i) { lo(it) }
        private fun endCell(end: DiffnEnd): Long = end.cell { lo(it) }

        private fun citeEnd(end: DiffnEnd) {
            if (end.variable >= 0) ge(end.variable, lo(end.variable))
        }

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
            val movingPrimary = if (expanded) affineEnd(primary, i) else null
            val movingOrthogonal = if (expanded) affineEnd(orthogonal, i) else null
            val movingPEnd = movingPrimary?.let { endCell(it) } ?: Long.MIN_VALUE
            val movingOEnd = movingOrthogonal?.let { endCell(it) } ?: Long.MIN_VALUE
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
                val pBySize = lastCell(pLo, w)
                val qBySize = lastCell(qLo, h)
                val pLink = affineEnd(primary, j)
                val qLink = affineEnd(orthogonal, j)
                val pEnd = if (pLink == null) pBySize else maxOf(pBySize, endCell(pLink))
                val qEnd = if (qLink == null) qBySize else maxOf(qBySize, endCell(qLink))
                if (!expanded && (pHi > pEnd || qHi > qEnd)) continue
                val pEntryBySize = firstBlockedOrigin(pHi, width)
                val qEntryBySize = firstBlockedOrigin(qHi, height)
                val pEntry = if (movingPrimary != null && movingPEnd >= pHi) Long.MIN_VALUE else pEntryBySize
                val qEntry = if (movingOrthogonal != null && movingOEnd >= qHi) Long.MIN_VALUE else qEntryBySize
                if (pEnd < from || pEntry > minOf(to, pEnd)) continue
                if (qEnd < oLo || qEntry > minOf(oHi, qEnd)) continue
                le(pos[j], pHi)
                if (pLink != null && pEnd > pBySize) citeEnd(pLink) else ge(pos[j], pLo)
                le(opos[j], qHi)
                if (qLink != null && qEnd > qBySize) citeEnd(qLink) else ge(opos[j], qLo)
                citeSize(primary, j, w)
                citeSize(orthogonal, j, h)
                if (movingPrimary != null && pEntry < pEntryBySize) {
                    citeEnd(movingPrimary)
                }
                if (movingOrthogonal != null && qEntry < qEntryBySize) {
                    citeEnd(movingOrthogonal)
                }
            }
        }

        // `i`'s origin moved to `bound` (`lower`) past columns it could not take.
        fun moved(i: Int, lower: Boolean, bound: Long) {
            if (lower) {
                ge(pos[i], lo(pos[i]))
                blocked(i, lo(pos[i]), bound - 1)
            } else {
                le(pos[i], hi(pos[i]))
                blocked(i, bound + 1, hi(pos[i]))
            }
        }

        // `i` has no column left: every column of its range is blocked.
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
        private val yCoords = LongArrayList()
        private val eventX = LongArrayList()
        private val eventCode = IntArrayList()
        private var yLeft = emptyIntArray()
        private var yRight = emptyIntArray()
        private var segAdd = emptyIntArray()
        private var segMin = emptyIntArray()
        private var sweepHasFeasible = false
        private var sweepFirst = 0L
        private var sweepLast = 0L
        private var compulsoryIds: IntArrayList? = null
        private var inCompulsory: BooleanArray? = null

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

        private fun hasCompulsoryPart(j: Int): Boolean {
            val w = primary.minimum(state, j)
            val h = orthogonal.minimum(state, j)
            if (w <= 0L || h <= 0L) return false
            val pc = state.intDomains[pos[j]]
            if (pc.max > endCell(primary, j, pc.min, w)) return false
            val oc = state.intDomains[opos[j]]
            return oc.max <= endCell(orthogonal, j, oc.min, h)
        }

        fun run(): Boolean {
            if (!expanded) {
                val ids = IntArrayList()
                val marks = if (uniqueOrigins) BooleanArray(n) else null
                for (j in 0 until n) {
                    state.finiteWork.check()
                    if (hasCompulsoryPart(j)) {
                        ids.add(j)
                        if (marks != null) marks[j] = true
                    }
                }
                if (ids.isEmpty()) return true
                if (uniqueOrigins) {
                    compulsoryIds = ids
                    inCompulsory = marks
                }
            }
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
            val m = entries.size
            if (m == 0) return true
            if (pMin == pMax) {
                val order = state.schedulingSort(m).sort(m) { a, b ->
                    orthogonalStarts[a].compareTo(orthogonalStarts[b])
                }
                return feasibleColumn(pMin, o.min, o.max, order) || failStuck(i)
            }
            var touchesMin = false
            var touchesMax = false
            for (r in 0 until m) {
                if (entries[r] <= pMin) touchesMin = true
                if (ends[r] >= pMax) touchesMax = true
                if (touchesMin && touchesMax) break
            }
            if (!touchesMin && !touchesMax) return true
            val order = state.schedulingSort(m).sort(m) { a, b ->
                orthogonalStarts[a].compareTo(orthogonalStarts[b])
            }
            val minBlocked = touchesMin && !feasibleColumn(pMin, o.min, o.max, order)
            val maxBlocked = touchesMax && !feasibleColumn(pMax, o.min, o.max, order)
            if (!minBlocked && !maxBlocked) return true

            sweepFeasibleRange(pMin, pMax, o.min, o.max, m)
            if (!sweepHasFeasible) return failStuck(i)
            val newMin = sweepFirst
            val newMax = sweepLast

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
            val marks = inCompulsory
            if (marks != null && !marks[i] && (newMin > pMin || newMax < pMax) && hasCompulsoryPart(i)) {
                marks[i] = true
                compulsoryIds?.add(i)
            }
            return true
        }

        // O(m log m) sweep-line with a min-cover segment tree over compressed orthogonal intervals,
        // finding the earliest and latest column in `[pMin, pMax]` that leaves an uncovered orthogonal coordinate.
        private fun sweepFeasibleRange(pMin: Long, pMax: Long, oMin: Long, oMax: Long, m: Int) {
            val yCount = compressOrthogonalCoords(oMin, oMax, m)
            val evCount = buildSweepEvents(pMin, pMax, oMin, oMax, m, yCount)
            val evOrder = state.schedulingSort(evCount).sort(evCount) { a, b ->
                eventX[a].compareTo(eventX[b])
            }
            val treeSize = maxOf(4, 4 * yCount)
            if (segAdd.size < treeSize) {
                segAdd = IntArray(treeSize)
                segMin = IntArray(treeSize)
            } else {
                segAdd.fill(0, 0, treeSize)
                segMin.fill(0, 0, treeSize)
            }
            var prevX = pMin
            var hasFeasible = false
            var firstFeasible = pMin
            var lastFeasible = pMax
            var idx = 0
            while (idx < evCount) {
                state.finiteWork.check()
                val ex = eventX[evOrder[idx]]
                if (ex > prevX && segMin[1] == 0) {
                    if (!hasFeasible) {
                        hasFeasible = true
                        firstFeasible = prevX
                    }
                    lastFeasible = ex - 1L
                }
                while (idx < evCount && eventX[evOrder[idx]] == ex) {
                    val code = eventCode[evOrder[idx++]]
                    val r = if (code >= 0) code else code.inv()
                    val delta = if (code >= 0) 1 else -1
                    segUpdate(1, 0, yCount - 1, yLeft[r], yRight[r], delta)
                }
                prevX = ex
            }
            if (segMin[1] == 0) {
                if (!hasFeasible) {
                    hasFeasible = true
                    firstFeasible = prevX
                }
                lastFeasible = pMax
            }
            sweepHasFeasible = hasFeasible
            sweepFirst = firstFeasible
            sweepLast = lastFeasible
        }

        private fun compressOrthogonalCoords(oMin: Long, oMax: Long, m: Int): Int {
            yCoords.clear()
            yCoords.add(oMin)
            for (r in 0 until m) {
                val yLo = maxOf(orthogonalStarts[r], oMin)
                val yHi = minOf(orthogonalEnds[r], oMax)
                yCoords.add(yLo)
                if (yHi < oMax) yCoords.add(yHi + 1L)
            }
            yCoords.sort()
            var yCount = 0
            for (k in 0 until yCoords.size) {
                val v = yCoords[k]
                if (yCount == 0 || yCoords[yCount - 1] != v) yCoords[yCount++] = v
            }
            return yCount
        }

        @Suppress("LongParameterList")
        private fun buildSweepEvents(
            pMin: Long,
            pMax: Long,
            oMin: Long,
            oMax: Long,
            m: Int,
            yCount: Int,
        ): Int {
            if (yLeft.size < m) {
                yLeft = IntArray(m)
                yRight = IntArray(m)
            }
            eventX.clear()
            eventCode.clear()
            for (r in 0 until m) {
                val yLo = maxOf(orthogonalStarts[r], oMin)
                val yHi = minOf(orthogonalEnds[r], oMax)
                yLeft[r] = partitionPoint(0, yCount) { yCoords[it] < yLo }
                yRight[r] = if (yHi >= oMax) {
                    yCount - 1
                } else {
                    partitionPoint(0, yCount) { yCoords[it] < yHi + 1L } - 1
                }
                val xLo = maxOf(entries[r], pMin)
                val xHi = minOf(ends[r], pMax)
                eventX.add(xLo)
                eventCode.add(r)
                if (xHi < pMax) {
                    eventX.add(xHi + 1L)
                    eventCode.add(r.inv())
                }
            }
            return eventX.size
        }

        private fun segUpdate(node: Int, nl: Int, nr: Int, ql: Int, qr: Int, delta: Int) {
            if (ql <= nl && nr <= qr) {
                segAdd[node] += delta
            } else {
                val mid = (nl + nr) ushr 1
                if (ql <= mid) segUpdate(node shl 1, nl, mid, ql, qr, delta)
                if (qr > mid) segUpdate((node shl 1) or 1, mid + 1, nr, ql, qr, delta)
            }
            segMin[node] = if (nl == nr) {
                segAdd[node]
            } else {
                segAdd[node] + minOf(segMin[node shl 1], segMin[(node shl 1) or 1])
            }
        }

        private fun collect(i: Int, width: Long, height: Long) {
            entries.clear()
            ends.clear()
            orthogonalStarts.clear()
            orthogonalEnds.clear()
            val p = state.intDomains[pos[i]]
            val o = state.intDomains[opos[i]]
            val movingPrimary = if (expanded) liveAffineEnd(primary, i) else null
            val movingOrthogonal = if (expanded) liveAffineEnd(orthogonal, i) else null
            val movingPEnd = movingPrimary?.let { linkedEndCell(it) } ?: Long.MIN_VALUE
            val movingOEnd = movingOrthogonal?.let { linkedEndCell(it) } ?: Long.MIN_VALUE
            val ids = compulsoryIds
            if (ids != null) {
                for (k in 0 until ids.size) {
                    addObstacle(
                        i, ids[k], width, height, p, o,
                        movingPrimary, movingOrthogonal, movingPEnd, movingOEnd,
                    )
                }
            } else {
                for (j in 0 until n) {
                    addObstacle(
                        i, j, width, height, p, o,
                        movingPrimary, movingOrthogonal, movingPEnd, movingOEnd,
                    )
                }
            }
        }

        @Suppress("LongParameterList")
        private fun addObstacle(
            i: Int,
            j: Int,
            width: Long,
            height: Long,
            p: IntDomain,
            o: IntDomain,
            movingPrimary: DiffnEnd?,
            movingOrthogonal: DiffnEnd?,
            movingPEnd: Long,
            movingOEnd: Long,
        ) {
            state.finiteWork.check()
            if (j == i) return
            val w = primary.minimum(state, j)
            val h = orthogonal.minimum(state, j)
            if (w <= 0L || h <= 0L) return
            val pc = state.intDomains[pos[j]]
            val pEnd = endCell(primary, j, pc.min, w)
            if (pEnd < p.min || (!expanded && pc.max > pEnd)) return
            val pEntry = if (movingPrimary != null && movingPEnd >= pc.max) Long.MIN_VALUE
            else firstBlockedOrigin(pc.max, width)
            if (pEntry > minOf(p.max, pEnd)) return
            val oc = state.intDomains[opos[j]]
            val oEnd = endCell(orthogonal, j, oc.min, h)
            if (oEnd < o.min || (!expanded && oc.max > oEnd)) return
            val oEntry = if (movingOrthogonal != null && movingOEnd >= oc.max) Long.MIN_VALUE
            else firstBlockedOrigin(oc.max, height)
            if (oEntry > minOf(o.max, oEnd)) return

            entries.add(pEntry)
            ends.add(pEnd)
            orthogonalStarts.add(oEntry)
            orthogonalEnds.add(oEnd)
        }

        private fun endCell(axis: Axis, i: Int, origin: Long, size: Long): Long {
            val bySize = lastCell(origin, size)
            val link = liveAffineEnd(axis, i) ?: return bySize
            return maxOf(bySize, linkedEndCell(link))
        }

        private fun linkedEndCell(link: DiffnEnd): Long =
            link.cell { state.intDomains[it].min }

        private fun liveAffineEnd(axis: Axis, i: Int): DiffnEnd? =
            axis.affineEnd(i) { state.intDomains[it].min }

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
        val end = axis.affineEnd(before) { state.intDomains[it].min } ?: return false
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
