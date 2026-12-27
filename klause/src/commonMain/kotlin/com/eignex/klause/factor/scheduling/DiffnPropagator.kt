package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.scheduling.internals.DiffnScratch
import com.eignex.klause.factor.scheduling.internals.schedulingBuffers
import com.eignex.klause.factor.scheduling.internals.schedulingSort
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
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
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
    private val disjointOrigins = hasDisjointOrigins()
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

        val hasEndBounds: Boolean = ends != null && ends.any { it != null }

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

    private fun hasDisjointOrigins(): Boolean {
        val origins = IntHashSet(2 * n)
        for (origin in x.origins) if (!origins.add(origin)) return false
        for (origin in y.origins) if (!origins.add(origin)) return false
        x.sizeVars?.let { for (v in it) if (v in origins) return false }
        y.sizeVars?.let { for (v in it) if (v in origins) return false }
        for (i in 0 until n) {
            x.linkedEndVariable(i)?.let { if (it in origins) return false }
            y.linkedEndVariable(i)?.let { if (it in origins) return false }
        }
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
        val scratch = state.schedulingBuffers().diffn(n)
        val checkPairs = varSize || hasDegenerateFixedSize
        snapshotBoxes(state, scratch, includePairStats = checkPairs)
        // Forced overlap can survive without a compulsory part. Empty strict boxes also require separation.
        if (checkPairs) {
            pairConflictReason(state, scratch)?.let {
                state.propagatorFailures[this] = it
                return false
            }
        }
        // A shared movable origin can turn expansion into a bound crawl before the pair check sees the conflict.
        val expanded = varSize && coupledOrigins.all { state.intDomains[it].isFixed }
        buildObstacleCandidates(scratch, expanded)
        if (scratch.candCount == 0) return true
        return runSweep(state, factorId, scratch, xAxis = true, expanded) &&
            runSweep(state, factorId, scratch, xAxis = false, expanded)
    }

    private fun snapshotBoxes(state: PropagationState, scratch: DiffnScratch, includePairStats: Boolean) {
        var maxXPos = 0L
        var maxYPos = 0L
        var maxXPair = Long.MIN_VALUE
        var maxYPair = Long.MIN_VALUE
        var hasNegPair = false
        val xMin = scratch.xMin
        val xMax = scratch.xMax
        val xSize = scratch.xSize
        val xEnd = scratch.xEnd
        val yMin = scratch.yMin
        val yMax = scratch.yMax
        val ySize = scratch.ySize
        val yEnd = scratch.yEnd
        val canVanish = scratch.canVanish
        for (j in 0 until n) {
            state.finiteWork.check()
            val xd = state.intDomains[x.origins[j]]
            val yd = state.intDomains[y.origins[j]]
            val w = x.minimum(state, j)
            val h = y.minimum(state, j)
            xMin[j] = xd.min
            xMax[j] = xd.max
            xSize[j] = w
            yMin[j] = yd.min
            yMax[j] = yd.max
            ySize[j] = h
            if (includePairStats) {
                val vanish = nonStrict && (x.canVanish(state, j, w) || y.canVanish(state, j, h))
                canVanish[j] = vanish
                if (!vanish) {
                    if (w > maxXPair) maxXPair = w
                    if (h > maxYPair) maxYPair = h
                    if (w < 0L || h < 0L) hasNegPair = true
                }
            }
            if (w > 0L && h > 0L) {
                xEnd[j] = endCell(state, x, j, xd.min, w)
                yEnd[j] = endCell(state, y, j, yd.min, h)
                if (w > maxXPos) maxXPos = w
                if (h > maxYPos) maxYPos = h
            }
        }
        scratch.maxXPos = maxXPos
        scratch.maxYPos = maxYPos
        scratch.maxXPair = maxXPair
        scratch.maxYPair = maxYPair
        scratch.hasNegativePairSize = hasNegPair
    }

    private fun buildObstacleCandidates(scratch: DiffnScratch, expanded: Boolean) {
        if (scratch.maxXPos <= 0L || scratch.maxYPos <= 0L) {
            scratch.candCount = 0
            return
        }
        val inCand = scratch.inCandidates
        val cands = scratch.candidates
        var count = 0
        for (j in 0 until n) {
            val ok = isCandidateObstacle(scratch, j, expanded)
            inCand[j] = ok
            if (ok) cands[count++] = j
        }
        scratch.candCount = count
    }

    // Without affine end links on an axis, a box can block another only if its span fits under the widest
    // possible target box on that axis; without expansion it must have its own compulsory part on both axes.
    private fun isCandidateObstacle(scratch: DiffnScratch, j: Int, expanded: Boolean): Boolean {
        if (scratch.xSize[j] <= 0L || scratch.ySize[j] <= 0L) return false
        if (!expanded) {
            return scratch.xMax[j] <= scratch.xEnd[j] && scratch.yMax[j] <= scratch.yEnd[j]
        }
        if (!x.hasEndBounds && saturatedAdd(scratch.xMax[j], 1L - scratch.maxXPos) > scratch.xEnd[j]) return false
        if (!y.hasEndBounds && saturatedAdd(scratch.yMax[j], 1L - scratch.maxYPos) > scratch.yEnd[j]) return false
        return true
    }

    private fun runSweep(
        state: PropagationState,
        factorId: Int,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
    ): Boolean {
        val xSize = scratch.xSize
        val ySize = scratch.ySize
        for (i in 0 until n) {
            state.finiteWork.check()
            if (xSize[i] <= 0L || ySize[i] <= 0L) continue
            if (!filterBox(state, factorId, scratch, xAxis, expanded, i)) return false
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun filterBox(
        state: PropagationState,
        factorId: Int,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
    ): Boolean {
        val pMin = scratch.min(xAxis)[i]
        val pMax = scratch.max(xAxis)[i]
        val oMin = scratch.min(!xAxis)[i]
        val oMax = scratch.max(!xAxis)[i]
        if (pMin == pMax && oMin == oMax) {
            return !isFixedBoxBlocked(state, scratch, xAxis, expanded, i) || failStuck(state, xAxis, expanded, i)
        }
        collectObstacles(state, scratch, xAxis, expanded, i)
        val m = scratch.obstacleCount
        if (m == 0) return true
        if (m == 1) {
            if (scratch.orthogonalStarts[0] > oMin || scratch.orthogonalEnds[0] < oMax) return true
            val e0 = scratch.entries[0]
            val end0 = scratch.ends[0]
            if (e0 <= pMin && end0 >= pMax) return failStuck(state, xAxis, expanded, i)
            val newMin = if (e0 <= pMin) end0 + 1L else pMin
            val newMax = if (end0 >= pMax) e0 - 1L else pMax
            if (newMin <= pMin && newMax >= pMax) return true
            return publishMove(state, factorId, scratch, xAxis, expanded, i, newMin, newMax)
        }
        return filterMultipleObstacles(state, factorId, scratch, xAxis, expanded, i)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun filterMultipleObstacles(
        state: PropagationState,
        factorId: Int,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
    ): Boolean {
        val pMin = scratch.min(xAxis)[i]
        val pMax = scratch.max(xAxis)[i]
        val oMin = scratch.min(!xAxis)[i]
        val oMax = scratch.max(!xAxis)[i]
        val m = scratch.obstacleCount
        val oStarts = scratch.orthogonalStarts
        if (pMin == pMax) {
            val order = state.schedulingSort(m).sort(m) { a, b -> oStarts[a].compareTo(oStarts[b]) }
            return scratch.feasibleColumn(state, m, pMin, oMin, oMax, order) ||
                failStuck(state, xAxis, expanded, i)
        }
        if (!scratch.touchesMin && !scratch.touchesMax) return true
        val order = state.schedulingSort(m).sort(m) { a, b -> oStarts[a].compareTo(oStarts[b]) }
        val minBlocked = scratch.touchesMin && !scratch.feasibleColumn(state, m, pMin, oMin, oMax, order)
        val maxBlocked = scratch.touchesMax && !scratch.feasibleColumn(state, m, pMax, oMin, oMax, order)
        if (!minBlocked && !maxBlocked) return true
        scratch.sweepFeasibleRange(state, pMin, pMax, oMin, oMax, m, needLast = maxBlocked)
        if (!scratch.sweepHasFeasible) return failStuck(state, xAxis, expanded, i)
        val newMin = scratch.sweepFirst
        val newMax = scratch.sweepLast
        if (newMin <= pMin && newMax >= pMax) return true
        return publishMove(state, factorId, scratch, xAxis, expanded, i, newMin, newMax)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun publishMove(
        state: PropagationState,
        factorId: Int,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
        newMin: Long,
        newMax: Long,
    ): Boolean {
        val primary = if (xAxis) x else y
        val pMinArr = scratch.min(xAxis)
        val pMaxArr = scratch.max(xAxis)
        val pEndArr = scratch.end(xAxis)
        val pSizeArr = scratch.size(xAxis)
        val movedLower = newMin > pMinArr[i]
        val movedUpper = newMax < pMaxArr[i]
        if (expanded && hasAnyExternalDiffn(state, factorId)) {
            sharedOrderConflict(state, factorId, xAxis, i, movedLower, movedUpper)?.let {
                state.propagatorFailures[this] = it
                return false
            }
        }
        val originVar = primary.origins[i]
        // Compute both ends before publishing a move: the origin may also be another box's dimension.
        if (movedLower) {
            val reason = movedReason(state, xAxis, expanded, i, true, newMin)
            if (!state.tightenIntMin(originVar, newMin, reason)) {
                return failMove(state, xAxis, expanded, i, true, newMin)
            }
        }
        if (movedUpper) {
            val reason = movedReason(state, xAxis, expanded, i, false, newMax)
            if (!state.tightenIntMax(originVar, newMax, reason)) {
                return failMove(state, xAxis, expanded, i, false, newMax)
            }
        }
        if (disjointOrigins) {
            val updated = state.intDomains[originVar]
            pMinArr[i] = updated.min
            pMaxArr[i] = updated.max
            pEndArr[i] = endCell(state, primary, i, updated.min, pSizeArr[i])
            if (!scratch.inCandidates[i] && isCandidateObstacle(scratch, i, expanded)) {
                scratch.inCandidates[i] = true
                scratch.candidates[scratch.candCount++] = i
            }
        } else {
            snapshotBoxes(state, scratch, includePairStats = false)
            buildObstacleCandidates(scratch, expanded)
        }
        return true
    }

    // When both coordinates of `i` are fixed, the first obstacle covering `(pMin, oMin)` proves `i` stuck.
    private fun isFixedBoxBlocked(
        state: PropagationState,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
    ): Boolean {
        val primary = if (xAxis) x else y
        val orthogonal = if (xAxis) y else x
        val pMaxArr = scratch.max(xAxis)
        val pEndArr = scratch.end(xAxis)
        val oMaxArr = scratch.max(!xAxis)
        val oEndArr = scratch.end(!xAxis)
        val pPoint = pMaxArr[i]
        val oPoint = oMaxArr[i]
        val oneMinusW = 1L - scratch.size(xAxis)[i]
        val oneMinusH = 1L - scratch.size(!xAxis)[i]
        val movingPrimary = if (expanded && primary.hasEndBounds) liveAffineEnd(state, primary, i) else null
        val movingOrthogonal = if (expanded && orthogonal.hasEndBounds) liveAffineEnd(state, orthogonal, i) else null
        val movingPEnd = movingPrimary?.let { linkedEndCell(state, it) } ?: Long.MIN_VALUE
        val movingOEnd = movingOrthogonal?.let { linkedEndCell(state, it) } ?: Long.MIN_VALUE
        val cands = scratch.candidates
        val candCount = scratch.candCount
        for (k in 0 until candCount) {
            state.finiteWork.check()
            val j = cands[k]
            if (j == i) continue
            val pEndJ = pEndArr[j]
            if (pEndJ < pPoint) continue
            val pMaxJ = pMaxArr[j]
            val pEntry = if (movingPrimary != null && movingPEnd >= pMaxJ) {
                Long.MIN_VALUE
            } else {
                saturatedAdd(pMaxJ, oneMinusW)
            }
            if (pEntry > pPoint || pEntry > pEndJ) continue
            val oEndJ = oEndArr[j]
            if (oEndJ < oPoint) continue
            val oMaxJ = oMaxArr[j]
            val oEntry = if (movingOrthogonal != null && movingOEnd >= oMaxJ) {
                Long.MIN_VALUE
            } else {
                saturatedAdd(oMaxJ, oneMinusH)
            }
            if (oEntry <= oPoint && oEntry <= oEndJ) return true
        }
        return false
    }

    private fun collectObstacles(
        state: PropagationState,
        scratch: DiffnScratch,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
    ) {
        val primary = if (xAxis) x else y
        val orthogonal = if (xAxis) y else x
        val pMaxArr = scratch.max(xAxis)
        val pEndArr = scratch.end(xAxis)
        val oMaxArr = scratch.max(!xAxis)
        val oEndArr = scratch.end(!xAxis)
        val pMinI = scratch.min(xAxis)[i]
        val pMaxI = pMaxArr[i]
        val oMinI = scratch.min(!xAxis)[i]
        val oMaxI = oMaxArr[i]
        val oneMinusW = 1L - scratch.size(xAxis)[i]
        val oneMinusH = 1L - scratch.size(!xAxis)[i]
        val movingPrimary = if (expanded && primary.hasEndBounds) liveAffineEnd(state, primary, i) else null
        val movingOrthogonal = if (expanded && orthogonal.hasEndBounds) liveAffineEnd(state, orthogonal, i) else null
        val movingPEnd = movingPrimary?.let { linkedEndCell(state, it) } ?: Long.MIN_VALUE
        val movingOEnd = movingOrthogonal?.let { linkedEndCell(state, it) } ?: Long.MIN_VALUE
        val cands = scratch.candidates
        val candCount = scratch.candCount
        val entries = scratch.entries
        val ends = scratch.ends
        val oStarts = scratch.orthogonalStarts
        val oEnds = scratch.orthogonalEnds
        var m = 0
        var touchesMin = false
        var touchesMax = false
        for (k in 0 until candCount) {
            state.finiteWork.check()
            val j = cands[k]
            if (j == i) continue
            val pEndJ = pEndArr[j]
            if (pEndJ < pMinI) continue
            val pMaxJ = pMaxArr[j]
            val pEntry = if (movingPrimary != null && movingPEnd >= pMaxJ) {
                Long.MIN_VALUE
            } else {
                saturatedAdd(pMaxJ, oneMinusW)
            }
            if (pEntry > pMaxI || pEntry > pEndJ) continue
            val oEndJ = oEndArr[j]
            if (oEndJ < oMinI) continue
            val oMaxJ = oMaxArr[j]
            val oEntry = if (movingOrthogonal != null && movingOEnd >= oMaxJ) {
                Long.MIN_VALUE
            } else {
                saturatedAdd(oMaxJ, oneMinusH)
            }
            if (oEntry > oMaxI || oEntry > oEndJ) continue
            entries[m] = pEntry
            ends[m] = pEndJ
            oStarts[m] = oEntry
            oEnds[m] = oEndJ
            m++
            if (pEntry <= pMinI) touchesMin = true
            if (pEndJ >= pMaxI) touchesMax = true
        }
        scratch.obstacleCount = m
        scratch.touchesMin = touchesMin
        scratch.touchesMax = touchesMax
    }

    private fun failStuck(state: PropagationState, xAxis: Boolean, expanded: Boolean, i: Int): Boolean {
        state.propagatorFailures[this] =
            Region(state, state.undo.size, state.currentLevel, xAxis, expanded).apply { stuck(i) }.literals()
        return false
    }

    // An origin move, recorded for `explain`; it rests on the compulsory parts that blocked the skipped columns.
    @Suppress("LongParameterList")
    private fun movedReason(
        state: PropagationState,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
        lower: Boolean,
        bound: Long,
    ): IntArray? {
        if (state.currentLevel == 0) return null
        if (!state.undoLogging) {
            return Region(state, state.undo.size, state.currentLevel, xAxis, expanded)
                .apply { moved(i, lower, bound) }.literals()
        }
        val flags = (if (xAxis) 0 else 1) or (if (expanded) EXPANDED else 0)
        val payload = intArrayOf(flags, i, if (lower) 1 else 0, (bound ushr 32).toInt(), bound.toInt())
        return state.lazyReason(payload)
    }

    @Suppress("LongParameterList")
    private fun failMove(
        state: PropagationState,
        xAxis: Boolean,
        expanded: Boolean,
        i: Int,
        lower: Boolean,
        bound: Long,
    ): Boolean {
        val primary = if (xAxis) x else y
        state.propagatorFailures[this] = Region(state, state.undo.size, state.currentLevel, xAxis, expanded).apply {
            moved(i, lower, bound)
            ownDomain(primary.origins[i])
        }.literals()
        return false
    }

    private fun endCell(state: PropagationState, axis: Axis, i: Int, origin: Long, size: Long): Long {
        val bySize = lastCell(origin, size)
        if (!axis.hasEndBounds) return bySize
        val link = liveAffineEnd(state, axis, i) ?: return bySize
        return maxOf(bySize, linkedEndCell(state, link))
    }

    private fun linkedEndCell(state: PropagationState, link: DiffnEnd): Long =
        link.cell { state.intDomains[it].min }

    private fun liveAffineEnd(state: PropagationState, axis: Axis, i: Int): DiffnEnd? =
        axis.affineEnd(i) { state.intDomains[it].min }

    private fun hasAnyExternalDiffn(state: PropagationState, factorId: Int): Boolean {
        if (factorId in state.refPayload.indices) {
            val cached = state.refPayload[factorId] as? Boolean
            if (cached != null) return cached
        }
        val shared = hasExternalAxisOrigin(state, factorId, x) || hasExternalAxisOrigin(state, factorId, y)
        if (factorId in state.refPayload.indices) state.refPayload[factorId] = shared
        return shared
    }

    private fun hasExternalAxisOrigin(state: PropagationState, factorId: Int, axis: Axis): Boolean {
        for (origin in axis.origins) {
            if (hasExternalOrigin(state, factorId, origin)) return true
        }
        return false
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
        val scratch = state.schedulingBuffers().diffn(n)
        snapshotBoxes(state, scratch, includePairStats = true)
        return pairConflictReason(state, scratch)
    }

    // Two boxes can have a forced overlap only if each box's origin span on both axes fits under its own size plus
    // the largest peer size; filtering wide boxes in O(n) avoids scanning O(n^2) unplaced pairs.
    private fun pairConflictReason(state: PropagationState, scratch: DiffnScratch): IntArray? {
        val xMin = scratch.xMin
        val xMax = scratch.xMax
        val xSize = scratch.xSize
        val yMin = scratch.yMin
        val yMax = scratch.yMax
        val ySize = scratch.ySize
        val canVanish = scratch.canVanish
        val maxX = scratch.maxXPair
        val maxY = scratch.maxYPair
        val filterBySpan = !scratch.hasNegativePairSize && maxX >= 0L && maxY >= 0L
        val cands = scratch.candidates
        var pairCount = 0
        for (i in 0 until n) {
            if (nonStrict && canVanish[i]) continue
            if (filterBySpan) {
                val xLim = saturatedAdd(saturatedAdd(xMin[i], xSize[i]), maxX)
                if (xLim < Long.MAX_VALUE && xMax[i] >= xLim) continue
                val yLim = saturatedAdd(saturatedAdd(yMin[i], ySize[i]), maxY)
                if (yLim < Long.MAX_VALUE && yMax[i] >= yLim) continue
            }
            cands[pairCount++] = i
        }
        if (pairCount < 2) return null
        for (a in 0 until pairCount) {
            val i = cands[a]
            for (b in a + 1 until pairCount) {
                state.finiteWork.check()
                val j = cands[b]
                val xOverlap = beforeDiffnEnd(xMax[i], xMin[j], xSize[j]) && beforeDiffnEnd(xMax[j], xMin[i], xSize[i])
                if (!xOverlap) continue
                val yOverlap = beforeDiffnEnd(yMax[i], yMin[j], ySize[j]) && beforeDiffnEnd(yMax[j], yMin[i], ySize[i])
                if (!yOverlap) continue
                return Region(state, state.undo.size, state.currentLevel, xAxis = true)
                    .apply { pair(i, j) }.literals()
            }
        }
        return null
    }

    private fun lastCell(origin: Long, size: Long): Long = saturatedAdd(origin, size - 1L)

    private fun firstBlockedOrigin(obstacleMax: Long, size: Long): Long = saturatedAdd(obstacleMax, 1L - size)

    private companion object {
        const val EXPANDED = 2
        val LOWER_FIRST = booleanArrayOf(true, false)
    }
}
