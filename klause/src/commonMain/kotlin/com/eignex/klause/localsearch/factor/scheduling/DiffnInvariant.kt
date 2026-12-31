package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.factor.scheduling.DIFFN_REPAIR_COMPOUND_CAP
import com.eignex.klause.factor.scheduling.DIFFN_REPAIR_PAIR_CAP
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.SCHEDULING_STRUCTURED_SWAP_CAP
import com.eignex.klause.factor.scheduling.SCHEDULING_SWAP_ATTEMPT_STRIDE
import com.eignex.klause.factor.scheduling.beforeDiffnEnd
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.klause.solution.Move.IntSet

internal inline fun Diffn.rectangle(
    i: Int,
    read: (Int) -> Long,
    visit: (x: Long, y: Long, width: Long, height: Long) -> Unit,
) {
    val w = if (widthVars == null) widths[i] else read(widthVars[i])
    val h = if (heightVars == null) heights[i] else read(heightVars[i])
    val x = read(xs[i])
    val y = read(ys[i])
    visit(x, y, w, h)
}

internal fun Diffn.overlaps(x: Long, y: Long, w: Long, h: Long, xj: Long, yj: Long, wj: Long, hj: Long): Boolean {
    if (nonStrict && (w == 0L || h == 0L || wj == 0L || hj == 0L)) return false
    return beforeDiffnEnd(x, xj, wj) && beforeDiffnEnd(xj, x, w) &&
        beforeDiffnEnd(y, yj, hj) && beforeDiffnEnd(yj, y, h)
}

internal class DiffnInvariant(private val boxes: Diffn) : Invariant {
    private val xs = boxes.xs
    private val ys = boxes.ys
    private val n = boxes.n

    // `ov < 0` means no override.
    private fun countOverlaps(state: LocalSearchState, ov: Int, nv: Long): Long {
        if (n < 2) return 0L
        val checkWork = if (ov < 0) null else state::checkScoringWork
        val ax = LongArray(n)
        val ay = LongArray(n)
        val aw = LongArray(n)
        val ah = LongArray(n)
        fun read(v: Int) = if (v == ov) nv else state.assignment.intValue(v)
        var active = 0
        for (i in 0 until n) {
            checkWork?.invoke()
            boxes.rectangle(i, ::read) { x, y, w, h ->
                if (boxes.nonStrict && (w == 0L || h == 0L)) return@rectangle
                if (w <= 0L || h <= 0L) return countOverlapsPairwise(state, ::read)
                ax[active] = x
                ay[active] = y
                aw[active] = w
                ah[active] = h
                active++
            }
        }
        return countPositiveRectOverlaps(ax, ay, aw, ah, active, checkWork)
    }

    private inline fun countOverlapsPairwise(state: LocalSearchState, read: (Int) -> Long): Long {
        var bad = 0L
        for (i in 0 until n) {
            boxes.rectangle(i, read) { x, y, w, h ->
                for (j in i + 1 until n) {
                    state.checkScoringWork()
                    boxes.rectangle(j, read) { xj, yj, wj, hj ->
                        if (boxes.overlaps(x, y, w, h, xj, yj, wj, hj)) bad++
                    }
                }
            }
        }
        return bad
    }

    // Only r reads the override, so both positions share the same neighbors.
    private fun overlapDelta(state: LocalSearchState, r: Int, variable: Int, value: Long): Int {
        var delta = 0
        boxes.rectangle(r, state.assignment::intValue) { x, y, w, h ->
            fun moved(v: Int) = if (v == variable) value else state.assignment.intValue(v)
            boxes.rectangle(r, ::moved) { newX, newY, newW, newH ->
                if (w == newW && h == newH) {
                    if (y == newY) return axisDelta(state, r, x, newX, w, y, h, horizontal = true)
                    if (x == newX) return axisDelta(state, r, y, newY, h, x, w, horizontal = false)
                }
                for (j in 0 until n) {
                    if (j == r) continue
                    state.checkScoringWork()
                    boxes.rectangle(j, state.assignment::intValue) { xj, yj, wj, hj ->
                        if (boxes.overlaps(x, y, w, h, xj, yj, wj, hj)) delta--
                        if (boxes.overlaps(newX, newY, newW, newH, xj, yj, wj, hj)) delta++
                    }
                }
            }
        }
        return delta
    }

    // Both positions have the same projection on the perpendicular axis.
    private fun axisDelta(
        state: LocalSearchState,
        r: Int,
        from: Long,
        to: Long,
        size: Long,
        cross: Long,
        span: Long,
        horizontal: Boolean,
    ): Int {
        if (from == to || (boxes.nonStrict && (size == 0L || span == 0L))) return 0
        val along = if (horizontal) xs else ys
        val across = if (horizontal) ys else xs
        val spans = if (horizontal) boxes.heights else boxes.widths
        val sizes = if (horizontal) boxes.widths else boxes.heights
        val spanVars = if (horizontal) boxes.heightVars else boxes.widthVars
        val sizeVars = if (horizontal) boxes.widthVars else boxes.heightVars
        var delta = 0
        for (j in 0 until n) {
            if (j == r) continue
            state.checkScoringWork()
            val otherCross = state.assignment.intValue(across[j])
            if (!beforeDiffnEnd(otherCross, cross, span)) continue
            val otherSpan = if (spanVars == null) spans[j] else state.assignment.intValue(spanVars[j])
            if (!beforeDiffnEnd(cross, otherCross, otherSpan)) continue
            val otherSize = if (sizeVars == null) sizes[j] else state.assignment.intValue(sizeVars[j])
            if (boxes.nonStrict && (otherSize == 0L || otherSpan == 0L)) continue
            val other = state.assignment.intValue(along[j])
            if (beforeDiffnEnd(from, other, otherSize) && beforeDiffnEnd(other, from, size)) delta--
            if (beforeDiffnEnd(to, other, otherSize) && beforeDiffnEnd(other, to, size)) delta++
        }
        return delta
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.longPayload[factorId] = countOverlaps(state, ov = -1, nv = 0L)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        state.longPayload[factorId] > 0L

    // Graded so a move that separates some but not all overlaps scores a real improvement.
    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = compressViolation(
        state.longPayload[factorId],
        state.violationSoftCap,
    )

    // A single-var move only changes pairs that include the moved rectangle, so the delta is O(n). A var
    // shared across rectangles falls back to the full recount.
    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val current = state.longPayload[factorId]
        val r = boxes.varToRectOf(intVar)
        val after = if (r < 0) {
            countOverlaps(state, intVar, newValue)
        } else {
            current + overlapDelta(state, r, intVar, newValue)
        }
        return state.violationChange(before = current, after = after)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        if (state.assignment.intValue(intVar) == oldValue) return
        // The move is already applied, so the after-pairs are read from the current assignment and the
        // before-pairs by overriding the moved variable back to oldValue.
        val r = boxes.varToRectOf(intVar)
        if (r < 0) {
            state.longPayload[factorId] = countOverlaps(state, ov = -1, nv = 0L)
        } else {
            state.longPayload[factorId] -= overlapDelta(state, r, intVar, oldValue)
        }
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId) || n < 2) return
        val start = state.rng.nextInt(n)
        val pairLimit = minOf(state.longPayload[factorId], DIFFN_REPAIR_PAIR_CAP.toLong()).toInt()
        var pairs = 0
        var compounds = 0

        fun separate(id: Int, current: Long, low: Long, high: Long) {
            val domain = state.rootDomains[id]
            if (low in domain && low != current) sink.addChannelingIntSet(state, id, low)
            if (high in domain && high != current) sink.addChannelingIntSet(state, id, high)
        }

        fun diagonal(i: Int, xi: Long, yi: Long, x: Long, y: Long) {
            if (compounds >= DIFFN_REPAIR_COMPOUND_CAP || (x == xi && y == yi) || !fits(state, i, x, y)) return
            val size = sink.size
            sink.addCompound(listOf(IntSet(xs[i], x), IntSet(ys[i], y)))
            if (sink.size > size) compounds++
        }

        for (oi in 0 until n) {
            val i = (start + oi) % n
            boxes.rectangle(i, state.assignment::intValue) { xi, yi, wi, hi ->
                for (oj in oi + 1 until n) {
                    state.checkScoringWork()
                    val j = (start + oj) % n
                    boxes.rectangle(j, state.assignment::intValue) other@{ xj, yj, wj, hj ->
                        if (!boxes.overlaps(xi, yi, wi, hi, xj, yj, wj, hj)) return@other
                        val before = sink.size
                        separate(xs[i], xi, xj - wi, xj + wj)
                        separate(ys[i], yi, yj - hi, yj + hj)
                        separate(xs[j], xj, xi - wj, xi + wi)
                        separate(ys[j], yj, yi - hj, yi + hi)
                        if (sink.size == before && compounds < DIFFN_REPAIR_COMPOUND_CAP) {
                            diagonal(i, xi, yi, xj - wi, yj - hi)
                            diagonal(i, xi, yi, xj - wi, yj + hj)
                            diagonal(i, xi, yi, xj + wj, yj - hi)
                            diagonal(i, xi, yi, xj + wj, yj + hj)
                        }
                        if (compounds < DIFFN_REPAIR_COMPOUND_CAP && xi != xj && yi != yj &&
                            fits(state, i, xj, yj) && fits(state, j, xi, yi)
                        ) {
                            val size = sink.size
                            sink.addCompound(swap(i, j, xi, yi, xj, yj))
                            if (sink.size > size) compounds++
                        }
                        if (++pairs == pairLimit) return
                    }
                }
            }
        }
    }

    private fun fits(state: LocalSearchState, i: Int, x: Long, y: Long): Boolean =
        x in state.rootDomains[xs[i]] && y in state.rootDomains[ys[i]]

    private fun swap(i: Int, j: Int, xi: Long, yi: Long, xj: Long, yj: Long): List<IntSet> =
        ArrayList<IntSet>(4).apply {
            if (xj != xi) add(IntSet(xs[i], xj))
            if (yj != yi) add(IntSet(ys[i], yj))
            if (xi != xj) add(IntSet(xs[j], xi))
            if (yi != yj) add(IntSet(ys[j], yi))
        }

    private fun movable(i: Int): Boolean {
        val x = xs[i]
        val y = ys[i]
        if (x == y || boxes.varToRectOf(x) != i || boxes.varToRectOf(y) != i) return false
        val width = boxes.widthVars?.get(i) ?: -1
        val height = boxes.heightVars?.get(i) ?: -1
        return width != x && width != y && height != x && height != y
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (n < 2 || isViolated(state, factorId)) return
        DiffnRelocations(boxes, factorId, state, sink).propose()
        attemptMoves(SCHEDULING_STRUCTURED_SWAP_CAP, SCHEDULING_SWAP_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val j = state.rng.nextInt(n)
            i != j && movable(i) && movable(j) && trySwap(state, sink, i, j)
        }
    }

    private fun trySwap(state: LocalSearchState, sink: MoveSink, i: Int, j: Int): Boolean {
        boxes.rectangle(i, state.assignment::intValue) { xi, yi, wi, hi ->
            boxes.rectangle(j, state.assignment::intValue) { xj, yj, wj, hj ->
                if (xi == xj && yi == yj) return false
                if (!fits(state, i, xj, yj) || !fits(state, j, xi, yi)) return false
                if (wi != wj || hi != hj) {
                    if (boxes.overlaps(xj, yj, wi, hi, xi, yi, wj, hj)) return false
                    for (k in 0 until n) {
                        if (k == i || k == j) continue
                        boxes.rectangle(k, state.assignment::intValue) { x, y, w, h ->
                            if (boxes.overlaps(xj, yj, wi, hi, x, y, w, h)) return false
                            if (boxes.overlaps(xi, yi, wj, hj, x, y, w, h)) return false
                        }
                    }
                }
                val parts = swap(i, j, xi, yi, xj, yj)
                if (parts.any { !sink.allowsInt(it.varId) }) return false
                sink.addCompound(parts)
            }
        }
        return true
    }
}
