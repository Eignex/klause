package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.violationChange
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd

internal class DiffnInvariant(
    private val xs: IntArray,
    private val ys: IntArray,
    private val widths: LongArray,
    private val heights: LongArray,
    private val widthVars: IntArray?,
    private val heightVars: IntArray?,
    private val nonStrict: Boolean,
    private val n: Int,
    private val varToRectOf: (Int) -> Int,
) : Invariant {

    // Rectangle components under an optional single-variable override (ov → nv).
    private fun rx(s: LocalSearchState, i: Int, ov: Int, nv: Long): Long = read(s, xs[i], ov, nv)

    private fun ry(s: LocalSearchState, i: Int, ov: Int, nv: Long): Long = read(s, ys[i], ov, nv)

    private fun rw(s: LocalSearchState, i: Int, ov: Int, nv: Long): Long =
        if (widthVars == null) widths[i] else read(s, widthVars[i], ov, nv)

    private fun rh(s: LocalSearchState, i: Int, ov: Int, nv: Long): Long =
        if (heightVars == null) heights[i] else read(s, heightVars[i], ov, nv)

    private fun read(s: LocalSearchState, variable: Int, ov: Int, nv: Long): Long =
        if (variable == ov) nv else s.assignment.intValue(variable)

    private fun overlaps(x1: Long, y1: Long, w1: Long, h1: Long, x2: Long, y2: Long, w2: Long, h2: Long): Boolean {
        if (nonStrict && (w1 == 0L || h1 == 0L || w2 == 0L || h2 == 0L)) return false
        return beforeDiffnEnd(x1, x2, w2) && beforeDiffnEnd(x2, x1, w1) &&
            beforeDiffnEnd(y1, y2, h2) && beforeDiffnEnd(y2, y1, h1)
    }

    // `ov < 0` means no override.
    private fun countOverlaps(state: LocalSearchState, ov: Int, nv: Long): Long {
        if (n < 2) return 0L
        val ax = LongArray(n)
        val ay = LongArray(n)
        val aw = LongArray(n)
        val ah = LongArray(n)
        var active = 0
        for (i in 0 until n) {
            val w = rw(state, i, ov, nv)
            val h = rh(state, i, ov, nv)
            if (nonStrict && (w == 0L || h == 0L)) continue
            if (w <= 0L || h <= 0L) return countOverlapsPairwise(state, ov, nv)
            ax[active] = rx(state, i, ov, nv)
            ay[active] = ry(state, i, ov, nv)
            aw[active] = w
            ah[active] = h
            active++
        }
        return countPositiveRectOverlaps(ax, ay, aw, ah, active)
    }

    private fun countOverlapsPairwise(state: LocalSearchState, ov: Int, nv: Long): Long {
        var bad = 0L
        for (i in 0 until n) {
            val xi = rx(state, i, ov, nv)
            val yi = ry(state, i, ov, nv)
            val wi = rw(state, i, ov, nv)
            val hi = rh(state, i, ov, nv)
            for (j in i + 1 until n) {
                if (overlapsRect(xi, yi, wi, hi, state, j, ov, nv)) bad++
            }
        }
        return bad
    }

    @Suppress("LongParameterList")
    private fun overlapsRect(
        x: Long,
        y: Long,
        w: Long,
        h: Long,
        state: LocalSearchState,
        j: Int,
        ov: Int,
        nv: Long,
    ): Boolean =
        overlaps(x, y, w, h, rx(state, j, ov, nv), ry(state, j, ov, nv), rw(state, j, ov, nv), rh(state, j, ov, nv))

    // Only r reads the override, so both positions share the same neighbors.
    private fun overlapDelta(state: LocalSearchState, r: Int, variable: Int, value: Long): Int {
        val x = rx(state, r, -1, 0L)
        val y = ry(state, r, -1, 0L)
        val w = rw(state, r, -1, 0L)
        val h = rh(state, r, -1, 0L)
        val newX = rx(state, r, variable, value)
        val newY = ry(state, r, variable, value)
        val newW = rw(state, r, variable, value)
        val newH = rh(state, r, variable, value)
        if (w == newW && h == newH) {
            if (y == newY) return axisDelta(state, r, x, newX, w, y, h, horizontal = true)
            if (x == newX) return axisDelta(state, r, y, newY, h, x, w, horizontal = false)
        }
        var delta = 0
        for (j in 0 until n) {
            if (j == r) continue
            val xj = rx(state, j, -1, 0L)
            val yj = ry(state, j, -1, 0L)
            val wj = rw(state, j, -1, 0L)
            val hj = rh(state, j, -1, 0L)
            if (overlaps(x, y, w, h, xj, yj, wj, hj)) delta--
            if (overlaps(newX, newY, newW, newH, xj, yj, wj, hj)) delta++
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
        if (from == to || (nonStrict && (size == 0L || span == 0L))) return 0
        val along = if (horizontal) xs else ys
        val across = if (horizontal) ys else xs
        var delta = 0
        for (j in 0 until n) {
            if (j == r) continue
            val otherCross = state.assignment.intValue(across[j])
            if (!beforeDiffnEnd(otherCross, cross, span)) continue
            val otherSpan = if (horizontal) rh(state, j, -1, 0L) else rw(state, j, -1, 0L)
            if (!beforeDiffnEnd(cross, otherCross, otherSpan)) continue
            val otherSize = if (horizontal) rw(state, j, -1, 0L) else rh(state, j, -1, 0L)
            if (nonStrict && (otherSize == 0L || otherSpan == 0L)) continue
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
        val r = varToRectOf(intVar)
        val after = if (r < 0) {
            countOverlaps(state, intVar, newValue)
        } else {
            current + overlapDelta(state, r, intVar, newValue)
        }
        return state.violationChange(before = current, after = after)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        if (state.assignment.intValue(intVar) == oldValue) return 0
        val before = state.longPayload[factorId]
        // The move is already applied, so the after-pairs are read from the current assignment and the
        // before-pairs by overriding the moved variable back to oldValue.
        val r = varToRectOf(intVar)
        val after = if (r < 0) {
            countOverlaps(state, ov = -1, nv = 0L)
        } else {
            before - overlapDelta(state, r, intVar, oldValue)
        }
        state.longPayload[factorId] = after
        return state.violationChange(before = before, after = after)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId) || n < 2) return
        val startOffset = state.rng.nextInt(n)
        var pairsProcessed = 0
        var compoundsAdded = 0
        for (oi in 0 until n) {
            if (pairsProcessed >= DIFFN_REPAIR_PAIR_CAP) break
            val i = (startOffset + oi) % n
            val xi = rx(state, i, -1, 0L)
            val yi = ry(state, i, -1, 0L)
            val wi = rw(state, i, -1, 0L)
            val hi = rh(state, i, -1, 0L)
            for (oj in oi + 1 until n) {
                if (pairsProcessed >= DIFFN_REPAIR_PAIR_CAP) break
                val j = (startOffset + oj) % n
                val xj = rx(state, j, -1, 0L)
                val yj = ry(state, j, -1, 0L)
                val wj = rw(state, j, -1, 0L)
                val hj = rh(state, j, -1, 0L)
                if (!overlaps(xi, yi, wi, hi, xj, yj, wj, hj)) continue
                pairsProcessed++
                val dxsI = state.rootDomains[xs[i]]
                val dysI = state.rootDomains[ys[i]]
                val dxsJ = state.rootDomains[xs[j]]
                val dysJ = state.rootDomains[ys[j]]
                val leftI = xj - wi
                val rightI = xj + wj
                val downI = yj - hi
                val upI = yj + hj
                val beforeI = sink.size
                if (leftI in dxsI && leftI != xi) sink.addChannelingIntSet(state, xs[i], leftI)
                if (rightI in dxsI && rightI != xi) sink.addChannelingIntSet(state, xs[i], rightI)
                if (downI in dysI && downI != yi) sink.addChannelingIntSet(state, ys[i], downI)
                if (upI in dysI && upI != yi) sink.addChannelingIntSet(state, ys[i], upI)
                val leftJ = xi - wj
                val rightJ = xi + wi
                val downJ = yi - hj
                val upJ = yi + hi
                if (leftJ in dxsJ && leftJ != xj) sink.addChannelingIntSet(state, xs[j], leftJ)
                if (rightJ in dxsJ && rightJ != xj) sink.addChannelingIntSet(state, xs[j], rightJ)
                if (downJ in dysJ && downJ != yj) sink.addChannelingIntSet(state, ys[j], downJ)
                if (upJ in dysJ && upJ != yj) sink.addChannelingIntSet(state, ys[j], upJ)
                if (compoundsAdded >= DIFFN_REPAIR_COMPOUND_CAP) continue
                if (sink.size == beforeI) {
                    // Only fall back to diagonal corner jumps when single-axis separations for rectangle i are blocked.
                    fun proposeDiagonal(nx: Long, ny: Long) {
                        if (compoundsAdded >= DIFFN_REPAIR_COMPOUND_CAP) return
                        if ((nx == xi && ny == yi) || nx !in dxsI || ny !in dysI) return
                        val before = sink.size
                        sink.addCompound(listOf(IntSet(xs[i], nx), IntSet(ys[i], ny)))
                        if (sink.size > before) compoundsAdded++
                    }
                    proposeDiagonal(leftI, downI)
                    proposeDiagonal(leftI, upI)
                    proposeDiagonal(rightI, downI)
                    proposeDiagonal(rightI, upI)
                }
                if (compoundsAdded < DIFFN_REPAIR_COMPOUND_CAP && xi != xj && yi != yj &&
                    xj in dxsI && yj in dysI && xi in dxsJ && yi in dysJ
                ) {
                    val before = sink.size
                    sink.addCompound(
                        listOf(
                            IntSet(xs[i], xj),
                            IntSet(ys[i], yj),
                            IntSet(xs[j], xi),
                            IntSet(ys[j], yi),
                        ),
                    )
                    if (sink.size > before) compoundsAdded++
                }
            }
        }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (n < 2 || isViolated(state, factorId)) return
        DiffnRelocations(
            xs,
            ys,
            widths,
            heights,
            widthVars,
            heightVars,
            nonStrict,
            factorId,
            state,
            sink,
        ).propose()
        attemptMoves(SCHEDULING_STRUCTURED_SWAP_CAP, SCHEDULING_SWAP_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val j = state.rng.nextInt(n)
            if (i == j || xs[i] == ys[i] || xs[j] == ys[j]) return@attemptMoves false
            if (varToRectOf(xs[i]) != i || varToRectOf(ys[i]) != i ||
                varToRectOf(xs[j]) != j || varToRectOf(ys[j]) != j
            ) {
                return@attemptMoves false
            }
            if (widthVars?.get(i) == xs[i] || widthVars?.get(i) == ys[i] ||
                widthVars?.get(j) == xs[j] || widthVars?.get(j) == ys[j] ||
                heightVars?.get(i) == xs[i] || heightVars?.get(i) == ys[i] ||
                heightVars?.get(j) == xs[j] || heightVars?.get(j) == ys[j]
            ) {
                return@attemptMoves false
            }
            val wi = rw(state, i, -1, 0L)
            val hi = rh(state, i, -1, 0L)
            val wj = rw(state, j, -1, 0L)
            val hj = rh(state, j, -1, 0L)
            val xi = state.assignment.intValue(xs[i])
            val yi = state.assignment.intValue(ys[i])
            val xj = state.assignment.intValue(xs[j])
            val yj = state.assignment.intValue(ys[j])
            if (xi == xj && yi == yj) return@attemptMoves false
            if (xj !in state.rootDomains[xs[i]] || yj !in state.rootDomains[ys[i]]) return@attemptMoves false
            if (xi !in state.rootDomains[xs[j]] || yi !in state.rootDomains[ys[j]]) return@attemptMoves false
            if ((wi != wj || hi != hj) && !swapPreservesFeasibility(state, i, j, xj, yj, wi, hi, xi, yi, wj, hj)) {
                return@attemptMoves false
            }
            val parts = ArrayList<Move>(4)
            if (xj != xi) parts.add(IntSet(xs[i], xj))
            if (yj != yi) parts.add(IntSet(ys[i], yj))
            if (xi != xj) parts.add(IntSet(xs[j], xi))
            if (yi != yj) parts.add(IntSet(ys[j], yi))
            if (parts.any { it is IntSet && !sink.allowsInt(it.varId) }) return@attemptMoves false
            sink.addCompound(parts)
            true
        }
    }

    @Suppress("LongParameterList")
    private fun swapPreservesFeasibility(
        state: LocalSearchState,
        i: Int,
        j: Int,
        nxi: Long,
        nyi: Long,
        wi: Long,
        hi: Long,
        nxj: Long,
        nyj: Long,
        wj: Long,
        hj: Long,
    ): Boolean {
        if (overlaps(nxi, nyi, wi, hi, nxj, nyj, wj, hj)) return false
        for (k in 0 until n) {
            if (k == i || k == j) continue
            val xk = rx(state, k, -1, 0L)
            val yk = ry(state, k, -1, 0L)
            val wk = rw(state, k, -1, 0L)
            val hk = rh(state, k, -1, 0L)
            if (overlaps(nxi, nyi, wi, hi, xk, yk, wk, hk)) return false
            if (overlaps(nxj, nyj, wj, hj, xk, yk, wk, hk)) return false
        }
        return true
    }

    // 2D bottom-left-fill (BLF) seeding: tries descending-area, descending-height, and x-release orders so tight 2D
    // packing boxes seed feasibly instead of overflowing a 1D x-strip.
    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        if (n == 0) return false
        val ws = LongArray(n) { rw(state, it, -1, 0L) }
        val hs = LongArray(n) { rh(state, it, -1, 0L) }
        val byArea = argsortBy(n) { a, b ->
            val cmp = compareAreaDesc(ws[a], hs[a], ws[b], hs[b])
            if (cmp != 0) cmp else state.rootDomains[xs[a]].min.compareTo(state.rootDomains[xs[b]].min)
        }
        if (seedBottomLeftFill(state, byArea, ws, hs)) return true
        val byHeight = argsortBy(n) { a, b ->
            val hCmp = hs[b].compareTo(hs[a])
            if (hCmp != 0) hCmp else ws[b].compareTo(ws[a])
        }
        if (seedBottomLeftFill(state, byHeight, ws, hs)) return true
        val byXMin = argsortBy(n) { a, b ->
            state.rootDomains[xs[a]].min.compareTo(state.rootDomains[xs[b]].min)
        }
        return seedBottomLeftFill(state, byXMin, ws, hs)
    }

    private fun compareAreaDesc(w1: Long, h1: Long, w2: Long, h2: Long): Int {
        val a1 = w1.toDouble() * h1.toDouble()
        val a2 = w2.toDouble() * h2.toDouble()
        return a2.compareTo(a1)
    }

    private fun seedBottomLeftFill(state: LocalSearchState, order: IntArray, ws: LongArray, hs: LongArray): Boolean {
        val placedX = LongArray(n)
        val placedY = LongArray(n)
        val placedW = LongArray(n)
        val placedH = LongArray(n)
        val outX = LongArray(n)
        val outY = LongArray(n)
        var placedCount = 0
        // Validate and record rectangles with both coordinates frozen first.
        for (i in 0 until n) {
            val xFrozen = state.assumptions.isFrozenInt(xs[i])
            val yFrozen = state.assumptions.isFrozenInt(ys[i])
            if (!xFrozen || !yFrozen) continue
            val xi = state.assignment.intValue(xs[i])
            val yi = state.assignment.intValue(ys[i])
            for (p in 0 until placedCount) {
                if (overlaps(xi, yi, ws[i], hs[i], placedX[p], placedY[p], placedW[p], placedH[p])) return false
            }
            placedX[placedCount] = xi
            placedY[placedCount] = yi
            placedW[placedCount] = ws[i]
            placedH[placedCount] = hs[i]
            outX[i] = xi
            outY[i] = yi
            placedCount++
        }
        val yCands = LongArrayList(n + 1)
        val xCands = LongArrayList(n + 1)
        for (oi in order.indices) {
            val i = order[oi]
            val xFrozen = state.assumptions.isFrozenInt(xs[i])
            val yFrozen = state.assumptions.isFrozenInt(ys[i])
            if (xFrozen && yFrozen) continue
            val wi = ws[i]
            val hi = hs[i]
            if (nonStrict && (wi == 0L || hi == 0L)) {
                outX[i] = if (xFrozen) state.assignment.intValue(xs[i]) else state.rootDomains[xs[i]].min
                outY[i] = if (yFrozen) state.assignment.intValue(ys[i]) else state.rootDomains[ys[i]].min
                continue
            }
            if (!placeRectangleBlf(
                    state, i, wi, hi,
                    placedX, placedY, placedW, placedH, placedCount,
                    outX, outY, yCands, xCands,
                )
            ) return false
            placedX[placedCount] = outX[i]
            placedY[placedCount] = outY[i]
            placedW[placedCount] = wi
            placedH[placedCount] = hi
            placedCount++
        }
        for (i in 0 until n) {
            if (!state.assumptions.isFrozenInt(xs[i])) state.assignment.setInt(xs[i], outX[i])
            if (!state.assumptions.isFrozenInt(ys[i])) state.assignment.setInt(ys[i], outY[i])
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun placeRectangleBlf(
        state: LocalSearchState,
        rect: Int,
        wi: Long,
        hi: Long,
        placedX: LongArray,
        placedY: LongArray,
        placedW: LongArray,
        placedH: LongArray,
        placedCount: Int,
        outX: LongArray,
        outY: LongArray,
        yCands: LongArrayList,
        xCands: LongArrayList,
    ): Boolean =
        firstEdge(state, ys[rect], yCands, placedCount, { saturatedAdd(placedY[it], placedH[it]) }) { y ->
            val x = firstEdge(
                state, xs[rect], xCands, placedCount,
                farEdge = {
                    if (beforeDiffnEnd(y, placedY[it], placedH[it]) && beforeDiffnEnd(placedY[it], y, hi)) {
                        saturatedAdd(placedX[it], placedW[it])
                    } else {
                        Long.MIN_VALUE
                    }
                },
            ) { x -> !overlapsAnyPlaced(x, y, wi, hi, placedX, placedY, placedW, placedH, placedCount) }
            if (x != null) {
                outX[rect] = x
                outY[rect] = y
            }
            x != null
        } != null

    // The least accepted value of [variable] among its minimum and the far edges of the placed rectangles.
    private inline fun firstEdge(
        state: LocalSearchState,
        variable: Int,
        candidates: LongArrayList,
        placedCount: Int,
        farEdge: (Int) -> Long,
        accepts: (Long) -> Boolean,
    ): Long? {
        if (state.assumptions.isFrozenInt(variable)) return state.assignment.intValue(variable).takeIf(accepts)
        val domain = state.rootDomains[variable]
        candidates.clear()
        candidates.add(domain.min)
        for (p in 0 until placedCount) {
            val edge = farEdge(p)
            if (edge > domain.min && edge <= domain.max) candidates.add(edge)
        }
        var last: Long? = null
        for (position in argsortBy(candidates.size) { a, b -> candidates[a].compareTo(candidates[b]) }) {
            val value = domain.ceilingOrNull(candidates[position]) ?: continue
            if (value == last) continue
            last = value
            if (accepts(value)) return value
        }
        return null
    }

    @Suppress("LongParameterList")
    private fun overlapsAnyPlaced(
        x: Long,
        y: Long,
        wi: Long,
        hi: Long,
        placedX: LongArray,
        placedY: LongArray,
        placedW: LongArray,
        placedH: LongArray,
        placedCount: Int,
    ): Boolean {
        for (p in 0 until placedCount) {
            if (overlaps(x, y, wi, hi, placedX[p], placedY[p], placedW[p], placedH[p])) return true
        }
        return false
    }
}
