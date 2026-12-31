package com.eignex.klause.propagation.factor.table

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.table.TABLE_MAX_BITSET_SPAN
import com.eignex.klause.factor.table.TABLE_RETAINED_COLUMNS
import com.eignex.klause.factor.table.TABLE_RETAINED_WORDS
import com.eignex.klause.factor.table.TABLE_SUPPORT_INDEX_MIN_TUPLES
import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.ExtensionalSupportProvider
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.LAZY_PAYLOAD
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.carvedAt
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.excludeInteriorIntValues
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.factor.table.internals.IntervalHistories
import com.eignex.klause.propagation.factor.table.internals.TablePausedSweep
import com.eignex.klause.propagation.factor.table.internals.TableStr2State
import com.eignex.klause.propagation.factor.table.internals.chargeTableWork
import com.eignex.klause.propagation.factor.table.internals.chargeTableWorkFunded
import com.eignex.klause.propagation.factor.table.internals.firstSetBit
import com.eignex.klause.propagation.factor.table.internals.lastSetBit
import com.eignex.klause.propagation.factor.table.internals.setBitRangeCount
import com.eignex.klause.propagation.factor.table.internals.supportsFunded
import com.eignex.klause.propagation.funded
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.klause.propagation.longAt
import com.eignex.klause.propagation.putLong
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.util.mergeIntervals
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

internal class TablePropagator(
    private val xs: IntArray,
    private val tuples: LongArray,
    private val arity: Int,
    private val numTuples: Int,
    private val hi: LongArray?,
    // Shared by a group's rows over one relation, so later rows with the same column bounds skip re-sweeping.
    private val groupCache: TableGroupCache? = null,
) : InterruptiblePropagator, ExtensionalSupportProvider {

    private val unarySupports = boundedUnarySupports()
    private val supportCache = groupCache ?: TableGroupCache(arity, tuples, hi)
    private val hasAliases: Boolean = arity > 1 && IntHashSet(arity).let { seen -> xs.any { !seen.add(it) } }

    override val expensiveBake: Boolean get() = unarySupports == null

    override fun interrupted(state: PropagationState, factorId: Int) {
        val s = state.refPayload[factorId] as? TableStr2State ?: return
        s.started = false
        s.resumeNext = true
    }

    override fun supportCounts(
        state: PropagationState,
        factorId: Int,
        variable: Int,
        values: LongArray,
        visit: () -> Boolean,
    ): ExtensionalSupportCounts? {
        val support = state.refPayload[factorId] as? TableStr2State ?: return null
        if (hi != null || !support.started || support.numValid == 0) return null
        var col = -1
        for (i in xs.indices) {
            if (!visit()) return null
            if (xs[i] == variable) {
                col = i
                break
            }
        }
        if (col < 0) return null
        val index = support.index
        val counts = IntArray(values.size)
        if (index != null) {
            if (!support.baselineMatches(visit)) return null
            val live = requireNotNull(support.live)
            for (i in values.indices) {
                counts[i] = index.columns[col].countLive(values[i], { live[it] }, visit) ?: return null
            }
        } else {
            for (i in 0 until support.numValid) {
                if (!visit()) return null
                val candidate = values.binarySearchLong(cellLo(support.validTuples[i], col))
                if (candidate >= 0) counts[candidate]++
            }
        }
        return ExtensionalSupportCounts(counts, support.numValid)
    }

    private fun cellLo(row: Int, col: Int): Long = tuples[row * arity + col]
    private fun cellHi(row: Int, col: Int): Long = hi?.get(row * arity + col) ?: tuples[row * arity + col]

    // Keep short-circuit scans on primitive indices even when explaining every discarded tuple.
    private inline fun allIndices(size: Int, matches: (Int) -> Boolean): Boolean {
        for (i in 0 until size) if (!matches(i)) return false
        return true
    }

    private fun boundedUnarySupports(): LongArray? {
        if (arity != 1 || numTuples > DEFAULT_DOMAIN_WALK_CAP) return null
        val supports = LongArrayList()
        for (row in 0 until numTuples) {
            val lo = cellLo(row, 0)
            val upper = cellHi(row, 0)
            val distance = upper - lo
            if (upper < lo || distance < 0 || distance >= DEFAULT_DOMAIN_WALK_CAP - supports.size) return null
            var value = lo
            while (true) {
                supports.add(value)
                if (value == upper) break
                value++
            }
        }
        val values = supports.toLongArray()
        values.sort()
        var kept = 0
        for (value in values) {
            if (kept == 0 || values[kept - 1] != value) values[kept++] = value
        }
        return values.copyOf(kept)
    }

    // STR2 is hole-aware GAC, so it watches every event kind.
    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(xs)

    override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        if (state.undoLogging) supportLoss(state, -1, state.undo.size) else collectHoleAndBoundAntecedents(state, xs)

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        if (payload.size == 1) return supportLoss(state, payload[0], atTrail)
        val value = longAt(payload, 2)
        return groundSupportLoss(state, payload[0], payload[1], value, atTrail)
    }

    // The conclusion identifies the ground cells that lost support. Other values' surviving tuples
    // cannot justify this deduction, so they need no historical support reconstruction.
    private fun groundSupportLoss(state: PropagationState, col: Int, kind: Int, value: Long, atTrail: Int): IntArray {
        val snapshot = ExplanationSnapshot(state, xs, atTrail)
        val out = LitSet()
        val order = ColumnOrder(xs, snapshot, skipCol = col, hasAliases = hasAliases)
        if (kind != VALUE) citeColumn(state, col, snapshot, order, out)
        val pick = IntArrayList()
        val bestLits = IntArrayList()
        visitRemovedRows(state, col, kind, value) { row ->
            state.checkFiniteWork()
            if (kind != VALUE && cellAt(state, row, col, snapshot, null) == Cell.KILLED) return@visitRemovedRows
            val killed = explainDeadRow(state, row, snapshot, order, out, pick, bestLits, knownKiller = -1)
            check(killed) { "a removed ground value must have no historical support" }
        }
        return out.toArray()
    }

    private fun visitRemovedRows(state: PropagationState, col: Int, kind: Int, value: Long, visit: (Int) -> Unit) {
        if ((kind == LOWER && value == Long.MIN_VALUE) || (kind == UPPER && value == Long.MAX_VALUE)) return
        val lower = if (kind == LOWER) Long.MIN_VALUE else if (kind == UPPER) value + 1 else value
        val upper = if (kind == UPPER) Long.MAX_VALUE else if (kind == LOWER) value - 1 else value
        val column = supportCache.supports { state.checkFiniteWork() }?.columns?.get(col)
        if (column != null) {
            column.forEachRow(lower, upper, visit) { state.checkFiniteWork() }
        } else {
            for (row in 0 until numTuples) {
                state.checkFiniteWork()
                if (cellLo(row, col) in lower..upper) visit(row)
            }
        }
    }

    // Reason for `col`'s prune at `atTrail`, or for running out of tuples when `col` = -1: the column's own domain,
    // and for each ruled-out tuple that held a removed value one column that ruled it out, preferring one already
    // cited, else a 1-literal killer or the one needing fewest literals.
    private fun supportLoss(state: PropagationState, col: Int, atTrail: Int): IntArray =
        if (col < 0) conflictSupportLoss(state, atTrail)
        else state.withReasonBuffer { columnSupportLoss(state, col, atTrail, it) }

    // Single-pass conflict explanation: checks cited columns first, then narrowed columns, exiting on the first
    // covered or 1-literal kill without buffering rows or rescanning the table.
    private fun conflictSupportLoss(state: PropagationState, atTrail: Int): IntArray {
        val snapshot = ExplanationSnapshot(state, xs, atTrail)
        val out = LitSet()
        val order = ColumnOrder(xs, snapshot, skipCol = -1, hasAliases = hasAliases)
        val pick = IntArrayList()
        val bestLits = IntArrayList()
        for (row in 0 until numTuples) {
            state.checkFiniteWork()
            if (!explainDeadRow(state, row, snapshot, order, out, pick, bestLits, knownKiller = -1)) {
                // The table cannot fail with a tuple standing, so a conflict found elsewhere rests on every domain.
                for (c in 0 until arity) columnLiterals(state, c, snapshot, out)
                return out.toArray()
            }
        }
        return out.toArray()
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun columnSupportLoss(
        state: PropagationState,
        col: Int,
        atTrail: Int,
        ruledOut: IntArrayList,
    ): IntArray {
        val snapshot = ExplanationSnapshot(state, xs, atTrail)
        val out = LitSet()
        val order = ColumnOrder(xs, snapshot, skipCol = col, hasAliases = hasAliases)
        citeColumn(state, col, snapshot, order, out)
        val colMin = snapshot.minima[col]
        val colMax = snapshot.maxima[col]
        val span = colMax - colMin
        val useMask = span in 0L..63L
        val fullMask = if (useMask) bitRangeMask(0, span.toInt()) else 0L
        var covMask = 0L
        var covEmpty = true
        var covLo = 0L
        var covHi = 0L
        val keptLo = if (!useMask && hi != null) LongArrayList() else null
        val keptHi = if (!useMask && hi != null) LongArrayList() else null
        val groundSupport = if (!useMask && hi == null) LongHashSet() else null
        val otherCols = order.cols
        for (row in 0 until numTuples) {
            state.checkFiniteWork()
            if (cellAt(state, row, col, snapshot, null) == Cell.KILLED) continue
            val a = maxOf(cellLo(row, col), colMin)
            val b = minOf(cellHi(row, col), colMax)
            val cellMask = if (useMask) bitRangeMask((a - colMin).toInt(), (b - colMin).toInt()) else 0L
            // Skip rows whose `col` values are already covered by an earlier standing tuple.
            val alreadySupported = when {
                useMask -> (cellMask and covMask.inv()) == 0L
                groundSupport != null -> a in groundSupport
                else -> !covEmpty && a >= covLo && b <= covHi
            }
            if (alreadySupported) continue
            var killer = -1
            var covered = false
            for (pos in otherCols.indices) {
                val c = otherCols[pos]
                val res = evalCell(state, row, c, snapshot, order, null)
                if (res == CELL_LIVE) continue
                if (res == CELL_COVERED) {
                    covered = true
                } else {
                    killer = c
                }
                break
            }
            if (covered) continue
            if (killer >= 0) {
                ruledOut.add(row)
                ruledOut.add(killer)
            } else if (useMask) {
                covMask = covMask or cellMask
                if (covMask == fullMask) return out.toArray()
            } else if (groundSupport != null) {
                groundSupport.add(a)
            } else {
                requireNotNull(keptLo).add(a)
                requireNotNull(keptHi).add(b)
                if (covEmpty) {
                    covLo = a
                    covHi = b
                    covEmpty = false
                } else if ((covHi == Long.MAX_VALUE || a <= covHi + 1L) &&
                    (covLo == Long.MIN_VALUE || b >= covLo - 1L)
                ) {
                    if (a < covLo) covLo = a
                    if (b > covHi) covHi = b
                }
                if (covLo == colMin && covHi == colMax) return out.toArray()
            }
        }
        if (ruledOut.isEmpty()) return out.toArray()
        val support = if (keptLo != null && keptHi != null) {
            mergeIntervals(keptLo, keptHi) { state.checkFiniteWork() }
        } else {
            null
        }
        val pick = IntArrayList()
        val bestLits = IntArrayList()
        var k = 0
        while (k < ruledOut.size) {
            state.checkFiniteWork()
            val row = ruledOut[k]
            val killer = ruledOut[k + 1]
            k += 2
            val a = maxOf(cellLo(row, col), colMin)
            val b = minOf(cellHi(row, col), colMax)
            val supported = when {
                useMask -> (bitRangeMask((a - colMin).toInt(), (b - colMin).toInt()) and covMask.inv()) == 0L
                groundSupport != null -> a in groundSupport
                else -> requireNotNull(support).covers(a, b)
            }
            if (supported) continue
            explainDeadRow(state, row, snapshot, order, out, pick, bestLits, knownKiller = killer)
        }
        return out.toArray()
    }

    private fun bitRangeMask(loBit: Int, hiBit: Int): Long {
        val width = hiBit - loBit + 1
        return if (width == 64) -1L else ((1L shl width) - 1L) shl loBit
    }

    // Explains a ruled-out row by checking cited columns first, then `knownKiller` (if any), then remaining uncited
    // columns (narrowed first). Stops immediately on a 0-new-literal hit or the first 1-literal uncited killer.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private fun explainDeadRow(
        state: PropagationState,
        row: Int,
        snapshot: ExplanationSnapshot,
        order: ColumnOrder,
        out: LitSet,
        pick: IntArrayList,
        bestLits: IntArrayList,
        knownKiller: Int,
    ): Boolean {
        val cols = order.cols
        val citedCount = order.citedCount
        var killed = false
        var bestCost = Int.MAX_VALUE
        var bestKind = CELL_LIVE
        var bestCol = -1
        var bestSingleLit = Lit.NONE

        for (pos in 0 until citedCount) {
            val c = cols[pos]
            pick.clear()
            val res = evalCell(state, row, c, snapshot, order, pick)
            if (res == CELL_LIVE) continue
            killed = true
            if (res == CELL_COVERED) return true
            if (res == CELL_KILLED_INTERIOR && allIndices(pick.size) { out.has(pick[it]) }) return true
            val cost = pick.size
            if (cost < bestCost) {
                bestCost = cost
                bestKind = res
                bestCol = c
                if (cost == 1) {
                    bestSingleLit = pick[0]
                } else {
                    copyInto(pick, bestLits)
                }
            }
        }
        if (bestCost == 1) {
            commitSingleLiteral(bestSingleLit, bestKind, bestCol, order, out)
            return true
        }
        if (knownKiller >= 0 && order.posOf[knownKiller] >= citedCount) {
            pick.clear()
            val res = evalCell(state, row, knownKiller, snapshot, order, pick)
            if (res != CELL_LIVE) {
                killed = true
                if (res == CELL_COVERED) return true
                if (res == CELL_KILLED_LOWER || res == CELL_KILLED_UPPER || pick.size == 1) {
                    commitSingleLiteral(pick[0], res, knownKiller, order, out)
                    order.promoteColumn(knownKiller)
                    return true
                }
                if (pick.size < bestCost) {
                    bestCost = pick.size
                    bestKind = res
                    bestCol = knownKiller
                    copyInto(pick, bestLits)
                }
            }
        }
        for (pos in citedCount until cols.size) {
            val c = cols[pos]
            if (c == knownKiller) continue
            pick.clear()
            val res = evalCell(state, row, c, snapshot, order, pick)
            if (res == CELL_LIVE) continue
            killed = true
            if (res == CELL_COVERED) return true
            if (res == CELL_KILLED_LOWER || res == CELL_KILLED_UPPER || pick.size == 1) {
                commitSingleLiteral(pick[0], res, c, order, out)
                order.promoteColumn(c)
                return true
            }
            if (pick.size < bestCost) {
                bestCost = pick.size
                bestKind = res
                bestCol = c
                copyInto(pick, bestLits)
            }
        }
        if (!killed) return false
        for (i in 0 until bestLits.size) out.add(bestLits[i])
        order.promoteColumn(bestCol)
        return true
    }

    private fun copyInto(src: IntArrayList, dst: IntArrayList) {
        dst.clear()
        for (i in 0 until src.size) dst.add(src[i])
    }

    private fun commitSingleLiteral(lit: Int, kind: Int, col: Int, order: ColumnOrder, out: LitSet) {
        out.add(lit)
        if (kind == CELL_KILLED_LOWER) {
            order.markLowerCited(col)
        } else if (kind == CELL_KILLED_UPPER) {
            order.markUpperCited(col)
        }
    }

    @Suppress("ReturnCount")
    private fun evalCell(
        state: PropagationState,
        row: Int,
        c: Int,
        snapshot: ExplanationSnapshot,
        order: ColumnOrder,
        into: IntArrayList?,
    ): Int {
        state.checkFiniteWork()
        val lo = cellLo(row, c)
        val hiC = cellHi(row, c)
        val min = snapshot.minima[c]
        val max = snapshot.maxima[c]
        if (hiC < min) {
            if (hiC < snapshot.rootMin[c] || order.lowerCited[c]) return CELL_COVERED
            into?.add(snapshot.lowerLiteral(c))
            return CELL_KILLED_LOWER
        }
        if (lo > max) {
            if (lo > snapshot.rootMax[c] || order.upperCited[c]) return CELL_COVERED
            into?.add(snapshot.upperLiteral(c))
            return CELL_KILLED_UPPER
        }
        if (lo <= min || hiC >= max || !snapshot.hasHoles[c]) return CELL_LIVE
        val before = into?.size ?: 0
        if (interiorCell(c, lo, hiC, snapshot, into) == Cell.LIVE) return CELL_LIVE
        if (into != null && into.size == before) return CELL_COVERED
        return CELL_KILLED_INTERIOR
    }

    private fun citeColumn(
        state: PropagationState,
        col: Int,
        snapshot: ExplanationSnapshot,
        order: ColumnOrder,
        out: LitSet,
    ) {
        val v = xs[col]
        val root = state.rootDomains[v]
        val d = snapshot.domains[col]
        var cited = false
        if (d.min > root.min) {
            out.add(snapshot.lowerLiteral(col))
            order.markLowerCited(col)
            cited = true
        }
        if (d.max < root.max) {
            out.add(snapshot.upperLiteral(col))
            order.markUpperCited(col)
            cited = true
        }
        if (d.holeCount > 0) {
            snapshot.intervals[v].cite(d.min, d.max, out::add)
            cited = true
        }
        if (cited) order.promoteColumn(col)
    }

    private enum class Cell { LIVE, KILLED }

    // When the cell missed column c's historical domain, adds the literals saying so: the bound it fell past and
    // each interior exclusion on the path. Root facts need no literal.
    @Suppress("NOTHING_TO_INLINE") // The support scan checks endpoints without collecting literals.
    private inline fun cellAt(
        state: PropagationState,
        row: Int,
        c: Int,
        snapshot: ExplanationSnapshot,
        into: IntArrayList?,
    ): Cell {
        state.checkFiniteWork()
        val lo = cellLo(row, c)
        val hiC = hi?.get(row * arity + c) ?: lo
        val min = snapshot.minima[c]
        val max = snapshot.maxima[c]
        if (hiC < min || lo > max) {
            if (into != null) {
                if (hiC < min && hiC >= snapshot.rootMin[c]) into.add(snapshot.lowerLiteral(c))
                if (lo > max && lo <= snapshot.rootMax[c]) into.add(snapshot.upperLiteral(c))
            }
            return Cell.KILLED
        }
        // A cell covering either endpoint or a contiguous domain has a witness even in a sparse domain.
        if (lo <= min || hiC >= max || !snapshot.hasHoles[c]) return Cell.LIVE
        return interiorCell(c, lo, hiC, snapshot, into)
    }

    private fun interiorCell(
        c: Int,
        lo: Long,
        hiC: Long,
        snapshot: ExplanationSnapshot,
        into: IntArrayList?,
    ): Cell {
        val d = snapshot.domains[c]
        if (lo == hiC) {
            if (lo in d) return Cell.LIVE
            val hole = snapshot.points.hole(c, lo, into != null)
            if (hole == CARVED_LATER) return Cell.LIVE
            if (hole >= 0) into?.add(hole)
            return Cell.KILLED
        }
        if (d.overlapsRange(lo, hiC)) return Cell.LIVE
        val history = snapshot.intervals[xs[c]]
        if (history.hasLaterHole(lo, hiC)) return Cell.LIVE
        if (into != null) history.cite(lo, hiC) { into.add(it) }
        return Cell.KILLED
    }

    // Historical bounds above the root and the holes carved on the path inside them.
    private fun columnLiterals(state: PropagationState, col: Int, snapshot: ExplanationSnapshot, out: LitSet) {
        val v = xs[col]
        val root = state.rootDomains[v]
        val d = snapshot.domains[col]
        if (d.min > root.min) out.add(snapshot.lowerLiteral(col))
        if (d.max < root.max) out.add(snapshot.upperLiteral(col))
        if (d.holeCount > 0) snapshot.intervals[v].cite(d.min, d.max, out::add)
    }

    // One explanation is synchronous, so its historical reads are stable. Keeping this cache local
    // avoids carrying domain references or carve positions across subsequent propagation and undo.
    private class ExplanationSnapshot(
        private val state: PropagationState,
        private val xs: IntArray,
        private val atTrail: Int,
    ) {
        private var intervalCache: IntervalHistories? = null
        private var pointCache: PointHistory? = null
        val intervals: IntervalHistories
            get() = intervalCache ?: IntervalHistories(state, atTrail).also { intervalCache = it }
        val points: PointHistory
            get() = pointCache ?: PointHistory(state, xs, atTrail).also { pointCache = it }

        val minima = LongArray(xs.size)
        val maxima = LongArray(xs.size)
        val rootMin = LongArray(xs.size)
        val rootMax = LongArray(xs.size)
        val hasHoles = BooleanArray(xs.size)
        val narrowed = BooleanArray(xs.size)
        val fixed = BooleanArray(xs.size)
        val domains = Array(xs.size) { col ->
            state.checkFiniteWork()
            val v = xs[col]
            val root = state.rootDomains[v]
            val domain = state.domainAt(v, atTrail)
            minima[col] = domain.min
            maxima[col] = domain.max
            rootMin[col] = root.min
            rootMax[col] = root.max
            hasHoles[col] = domain.holeCount != 0L
            narrowed[col] = domain !== root
            fixed[col] = domain.min == domain.max
            domain
        }
        private val lower = IntArray(xs.size) { -1 }
        private val upper = IntArray(xs.size) { -1 }

        fun lowerLiteral(col: Int): Int {
            if (lower[col] < 0) lower[col] = Lit.make(state.atomVarGe(xs[col], minima[col]), false)
            return lower[col]
        }

        fun upperLiteral(col: Int): Int {
            if (upper[col] < 0) upper[col] = Lit.make(state.atomVarLe(xs[col], maxima[col]), false)
            return upper[col]
        }
    }

    // Orders explanation columns with already-cited columns in `[0, citedCount)`, followed by fixed narrowed,
    // other narrowed, and root-unchanged columns so row scans hit covering killers first.
    private class ColumnOrder(
        private val xs: IntArray,
        snapshot: ExplanationSnapshot,
        skipCol: Int,
        private val hasAliases: Boolean,
    ) {
        val cols = IntArray(if (skipCol >= 0) xs.size - 1 else xs.size)
        val posOf = IntArray(xs.size) { -1 }
        val lowerCited = BooleanArray(xs.size)
        val upperCited = BooleanArray(xs.size)
        var citedCount = 0
            private set

        init {
            var w = 0
            for (c in xs.indices) if (c != skipCol && snapshot.fixed[c] && snapshot.narrowed[c]) place(c, w++)
            for (c in xs.indices) if (c != skipCol && !snapshot.fixed[c] && snapshot.narrowed[c]) place(c, w++)
            for (c in xs.indices) if (c != skipCol && !snapshot.narrowed[c]) place(c, w++)
        }

        private fun place(c: Int, pos: Int) {
            cols[pos] = c
            posOf[c] = pos
        }

        fun markLowerCited(c: Int) {
            lowerCited[c] = true
            if (!hasAliases) return
            val v = xs[c]
            for (k in xs.indices) if (xs[k] == v) lowerCited[k] = true
        }

        fun markUpperCited(c: Int) {
            upperCited[c] = true
            if (!hasAliases) return
            val v = xs[c]
            for (k in xs.indices) if (xs[k] == v) upperCited[k] = true
        }

        fun promoteColumn(c: Int) {
            promoteSingle(c)
            if (!hasAliases) return
            val v = xs[c]
            for (k in xs.indices) if (k != c && xs[k] == v) promoteSingle(k)
        }

        private fun promoteSingle(c: Int) {
            val pos = posOf[c]
            if (pos < citedCount || pos < 0) return
            val displaced = cols[citedCount]
            cols[citedCount] = c
            posOf[c] = citedCount
            cols[pos] = displaced
            posOf[displaced] = pos
            citedCount++
        }
    }

    private class PointHistory(
        private val state: PropagationState,
        private val xs: IntArray,
        private val atTrail: Int,
    ) {
        private val firstKey = LongArray(xs.size)
        private val firstHole = IntArray(xs.size) { UNKNOWN }
        private val holes = arrayOfNulls<MutableLongIntMap>(xs.size)

        // Keep one hole inline per column. A lookup without a citation must not intern an atom.
        // Nonnegative entries are literals, negative entries describe the historical membership.
        fun hole(col: Int, value: Long, cite: Boolean): Int {
            val first = firstHole[col] == UNKNOWN || firstKey[col] == value
            var entry = if (first) firstHole[col] else holes[col]?.getOrDefault(value, UNKNOWN) ?: UNKNOWN
            if (entry == UNKNOWN) {
                val pos = state.carvedAt(xs[col], value)
                entry = when {
                    pos < 0 -> UNRECORDED
                    pos > atTrail -> CARVED_LATER
                    else -> UNCITED
                }
            } else if (entry != UNCITED || !cite) {
                return entry
            }
            if (entry == UNCITED && cite) entry = Lit.make(state.atomVarEq(xs[col], value), true)
            if (first) {
                firstKey[col] = value
                firstHole[col] = entry
            } else {
                val cache = holes[col] ?: MutableLongIntMap().also { holes[col] = it }
                cache.put(value, entry)
            }
            return entry
        }
    }

    private class LitSet {
        private var first = Lit.NONE
        private var seen: IntHashSet? = null
        private var lits: IntArrayList? = null

        fun has(lit: Int) = first == lit || seen?.contains(lit) == true

        fun add(lit: Int) {
            if (first == lit) return
            if (first == Lit.NONE) {
                first = lit
                return
            }
            val rest = seen ?: IntHashSet().also { seen = it }
            if (rest.add(lit)) {
                val out = lits ?: IntArrayList().also {
                    it.add(first)
                    lits = it
                }
                out.add(lit)
            }
        }

        fun toArray(): IntArray = lits?.toIntArray() ?: if (first == Lit.NONE) intArrayOf() else intArrayOf(first)
    }

    // STR2 (Lecoutre, "STR2: optimized simple tabular reduction for table constraints", Constraints 16(4), 2011,
    // https://doi.org/10.1007/s10601-011-9107-6) over a sparse set of live tuples whose size
    // `TableStr2State.numValid` is trailed, so a pop restores it in O(1). A short-support cell is feasible when its
    // interval meets the live domain, and supports every live value it covers.
    @Suppress("ReturnCount")
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val payload = state.refPayload[factorId]
        val existing = payload as? TableStr2State
        val paused = existing?.pausedSweep
        if (paused != null && paused.steps != null) {
            if (paused.valid(state, factorId)) {
                existing.started = false
                val ok = paused.advance(state, requireNotNull(paused.steps))
                existing.resumeNext = false
                if (ok && state.hasIntEventDirtyVars(factorId)) state.propEnq(factorId)
                return ok
            }
            paused.drop()
            existing.resumeNext = true
        }
        val dirty = state.drainIntEventDirtyVars(factorId)
        if ((existing?.started ?: (payload === NoopStarted)) && dirty.isEmpty()) return true
        // Unary supports are unconditional facts. Root folding retains them without walking the span;
        // search pruning uses STR2 to preserve its bound and hole explanations.
        val supports = unarySupports
        if (supports != null && state.currentLevel == 0 && !state.undoLogging) {
            val ok = state.restrictIntToSurvivors(xs[0], supports)
            if (ok) state.refPayload[factorId] = NoopStarted
            return ok
        }
        // The bitset support map is sized to the column span; wider columns take the value-keyed path.
        val bitsetEligible = allIndices(arity) { col ->
            val d = state.intDomains[xs[col]]
            d.min >= Int.MIN_VALUE.toLong() && d.max <= Int.MAX_VALUE.toLong() && d.max - d.min < TABLE_MAX_BITSET_SPAN
        }
        // Under full contiguous domains, whether the sweep prunes is a function of (relation, column bounds), so
        // once one row of a group records a no-prune verdict, siblings with the same bounds skip their sweep. A
        // hole could remove a value's only support, so contiguity is required.
        val gc = groupCache
        if (gc != null && bitsetEligible && gc.matchesNoop { state.intDomains[xs[it]] }) {
            // No live set: each row would otherwise allocate its own O(numTuples) index, which dominates peak
            // memory on the largest tables.
            if (existing == null) state.refPayload[factorId] = NoopStarted
            return true
        }
        val s = existing ?: prepareLiveSet(state, factorId, payload as? ColdPrepare)
        if (s.resumeNext) return propagateResumable(state, factorId, s, bitsetEligible)
        return propagateDirect(state, s, bitsetEligible)
    }

    private fun propagateDirect(state: PropagationState, s: TableStr2State, bitsetEligible: Boolean): Boolean {
        try {
            val gc = groupCache
            var contiguous = false
            var mins: LongArray? = null
            var maxs: LongArray? = null
            if (gc != null && bitsetEligible && !gc.hasNoop) {
                contiguous = true
                mins = LongArray(arity)
                maxs = LongArray(arity)
                for (col in 0 until arity) {
                    state.checkFiniteWork()
                    val d = state.intDomains[xs[col]]
                    mins[col] = d.min
                    maxs[col] = d.max
                    if (d.holeCount != 0L) contiguous = false
                }
            }
            val ok = if (bitsetEligible) propagateBitset(state, s) else propagateWide(state, s)
            if (ok) {
                s.commit()
                if (gc != null && contiguous && mins != null && maxs != null) {
                    gc.recordIfUnchanged(mins, maxs) { col ->
                        state.checkFiniteWork()
                        state.intDomains[xs[col]]
                    }
                }
            }
            return ok
        } catch (stop: FinitePropagationInterrupted) {
            s.started = false
            s.resumeNext = true
            throw stop
        }
    }

    private fun propagateResumable(
        state: PropagationState,
        factorId: Int,
        s: TableStr2State,
        bitsetEligible: Boolean,
    ): Boolean {
        val paused = s.ensurePausedSweep()
        paused.snapshotDomains(state)
        val pass = iterator<Boolean?> {
            yield(runResumableSweep(state, s, paused, bitsetEligible))
        }
        s.started = false
        val ok = paused.advance(state, pass)
        s.resumeNext = false
        if (ok && state.hasIntEventDirtyVars(factorId)) state.propEnq(factorId)
        return ok
    }

    private suspend fun SequenceScope<Boolean?>.runResumableSweep(
        state: PropagationState,
        s: TableStr2State,
        paused: TablePausedSweep,
        bitsetEligible: Boolean,
    ): Boolean {
        val gc = groupCache
        var contiguous = false
        var mins: LongArray? = null
        var maxs: LongArray? = null
        if (gc != null && bitsetEligible && !gc.hasNoop) {
            contiguous = true
            mins = LongArray(arity)
            maxs = LongArray(arity)
            for (col in 0 until arity) {
                funded { state.checkFiniteWork() }
                val d = state.intDomains[xs[col]]
                mins[col] = d.min
                maxs[col] = d.max
                if (d.holeCount != 0L) contiguous = false
            }
        }
        val ok = if (bitsetEligible) {
            propagateBitsetFunded(state, s, paused)
        } else {
            propagateWideFunded(state, s, paused)
        }
        if (ok) {
            s.run { commitFunded() }
            if (gc != null && contiguous && mins != null && maxs != null) {
                gc.recordIfUnchanged(mins, maxs, onStep = { funded { state.checkFiniteWork() } }) {
                    state.intDomains[xs[it]]
                }
            }
        }
        return ok
    }

    // Persists cold support-index construction and row-index filling across short grants. Neither depends on
    // current domains or trail state, so partial progress survives wakes and undo.
    private inner class ColdPrepare(private val state: PropagationState) {
        private var indexDone = hi != null || numTuples < TABLE_SUPPORT_INDEX_MIN_TUPLES || supportCache.isPrepared
        private var index: ExtensionalSupportIndex? =
            if (hi == null && numTuples >= TABLE_SUPPORT_INDEX_MIN_TUPLES && supportCache.isPrepared) {
                supportCache.preparedIndex()
            } else {
                null
            }
        private var indexSteps: Iterator<Boolean?>? = null
        private var validTuples: IntArray? = null
        private var nextRow = 0
        private var paused = false

        fun advance(): TableStr2State {
            if (!indexDone) {
                val steps = indexSteps ?: iterator<Boolean?> {
                    index = supportsFunded(supportCache, state)
                    yield(true)
                }.also { indexSteps = it }
                if (steps.next() == null) {
                    paused = true
                    throw FinitePropagationInterrupted()
                }
                indexSteps = null
                indexDone = true
            }
            val rows = validTuples ?: IntArray(numTuples).also { validTuples = it }
            while (nextRow < numTuples) {
                try {
                    state.checkFiniteWork()
                } catch (stop: FinitePropagationInterrupted) {
                    paused = true
                    throw stop
                }
                rows[nextRow] = nextRow
                nextRow++
            }
            val fresh = TableStr2State(rows, numTuples, state, xs, index)
            if (paused) fresh.resumeNext = true
            return fresh
        }
    }

    // Every tuple starts live: a row reaching here has filtered nothing yet.
    private fun prepareLiveSet(state: PropagationState, factorId: Int, pending: ColdPrepare?): TableStr2State {
        val prep = pending ?: ColdPrepare(state).also { state.refPayload[factorId] = it }
        val fresh = prep.advance()
        state.refPayload[factorId] = fresh
        return fresh
    }

    private inline fun rowFeasible(state: PropagationState, row: Int, poll: () -> Unit): Boolean {
        for (col in 0 until arity) {
            poll()
            val domain = state.intDomains[xs[col]]
            val lo = cellLo(row, col)
            val upper = cellHi(row, col)
            if (lo == upper) {
                if (lo !in domain) return false
            } else if (!domain.overlapsRange(lo, upper)) return false
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private inline fun rowFeasibleBitset(
        rowBase: Int,
        checkCols: IntArray,
        checkCount: Int,
        domLo: LongArray,
        domHi: LongArray,
        sparseDomains: Array<IntDomain?>,
        poll: () -> Unit,
        charge: (Long) -> Unit,
    ): Boolean {
        val hiArr = hi
        if (hiArr == null) {
            for (j in 0 until checkCount) {
                if (j > 0) poll()
                val col = checkCols[j]
                val value = tuples[rowBase + col]
                val lo = domLo[col]
                val upper = domHi[col]
                if (value < lo || value > upper) {
                    charge((col + 1 - j).toLong())
                    return false
                }
                val sparse = sparseDomains[col]
                if (sparse != null && value > lo && value < upper && value !in sparse) {
                    charge((col + 1 - j).toLong())
                    return false
                }
            }
            return true
        }
        for (j in 0 until checkCount) {
            if (j > 0) poll()
            val col = checkCols[j]
            val cell = rowBase + col
            val cLo = tuples[cell]
            val cHi = hiArr[cell]
            val dLo = domLo[col]
            val dHi = domHi[col]
            if (cHi < dLo || cLo > dHi) {
                charge((col + 1 - j).toLong())
                return false
            }
            val sparse = sparseDomains[col]
            if (sparse != null && cLo > dLo && cHi < dHi) {
                if (cLo == cHi) {
                    if (cLo !in sparse) {
                        charge((col + 1 - j).toLong())
                        return false
                    }
                } else if (!sparse.overlapsRange(cLo, cHi)) {
                    charge((col + 1 - j).toLong())
                    return false
                }
            }
        }
        return true
    }

    internal class BitsetScratch(val capacity: Int) {
        val domLo = LongArray(capacity)
        val domHi = LongArray(capacity)
        val sparseDomains = arrayOfNulls<IntDomain>(capacity)
        val supportBits = arrayOfNulls<LongArray>(capacity)
        val wordCounts = IntArray(capacity)
        val remainingSupports = IntArray(capacity)
        val activeCols = IntArray(capacity)
        val checkCols = IntArray(capacity)
        var activeCount = 0
        var activeOrderChanged = false
        var lastSweepSupportVisits = 0L
        var retiredPruneWork = 0L
        val removeBuf = LongArrayList()
        var allocatedWords = 0L
            private set

        fun resetColumn(col: Int, d: IntDomain, hasIntervals: Boolean) {
            // Ground cells only set live-domain bits; interval cells can also set interior holes,
            // so interval tables count down the full domain span as a sound completion threshold.
            remainingSupports[col] = if (hasIntervals) (d.max - d.min + 1L).toInt() else d.valueCount.toInt()
            // The forward and reverse scans visit exactly the current span, including after undo.
            val words = ((d.max - d.min + 64) ushr 6).toInt()
            wordCounts[col] = words
            val bits = supportBits[col]
            if (bits != null && bits.size >= words) {
                bits.fill(0L, 0, words)
            } else {
                allocatedWords += words - (bits?.size ?: 0)
                supportBits[col] = LongArray(words)
            }
        }
    }

    private fun propagateBitset(state: PropagationState, s: TableStr2State): Boolean {
        val delta = s.beginSweep()
        val scratch = state.tableBitsetScratch?.takeIf { it.capacity >= arity } ?: BitsetScratch(arity)
        state.tableBitsetScratch = null
        val status = sweepBitsetSupportsDirect(state, s, scratch, delta)
        val ok = when (status) {
            SWEEP_CONFLICT -> false
            SWEEP_ALL_SUPPORTED -> true
            else -> pruneBitsetColumnsDirect(state, scratch)
        }
        if (scratch.capacity <= TABLE_RETAINED_COLUMNS && scratch.allocatedWords <= TABLE_RETAINED_WORDS) {
            state.tableBitsetScratch = scratch
        }
        return ok
    }

    private fun sweepBitsetSupportsDirect(
        state: PropagationState,
        s: TableStr2State,
        scratch: BitsetScratch,
        delta: Boolean,
    ): Int = sweepBitsetSupports(
        state = state,
        s = s,
        scratch = scratch,
        delta = delta,
        poll = { state.checkFiniteWork() },
        charge = { chargeTableWork(state, it) },
        rebuildLive = { s.rebuildLive() },
    )

    private fun pruneBitsetColumnsDirect(state: PropagationState, scratch: BitsetScratch): Boolean =
        pruneBitsetColumns(
            state = state,
            scratch = scratch,
            poll = { state.checkFiniteWork() },
            charge = { chargeTableWork(state, it) },
            coarseReason = { collectHoleAndBoundAntecedents(state, xs) },
            tightenBounds = { col, minSup, maxSup, sharedReason ->
                tightenColumnBounds(state, col, minSup, maxSup, sharedReason)
            },
            exclude = { col, values, sharedReason -> excludeUnsupported(state, col, values, sharedReason) },
        )

    private suspend fun SequenceScope<Boolean?>.propagateBitsetFunded(
        state: PropagationState,
        s: TableStr2State,
        paused: TablePausedSweep,
    ): Boolean {
        val delta = s.run { beginSweepFunded() }
        val scratch = state.tableBitsetScratch?.takeIf { it.capacity >= arity } ?: BitsetScratch(arity)
        state.tableBitsetScratch = null
        val status = sweepBitsetSupports(
            state = state,
            s = s,
            scratch = scratch,
            delta = delta,
            poll = { funded { state.checkFiniteWork() } },
            charge = { chargeTableWorkFunded(state, it) },
            rebuildLive = { s.run { rebuildLiveFunded() } },
        )
        val ok = when (status) {
            SWEEP_CONFLICT -> false
            SWEEP_ALL_SUPPORTED -> true
            else -> pruneBitsetColumns(
                state = state,
                scratch = scratch,
                poll = { funded { state.checkFiniteWork() } },
                charge = { chargeTableWorkFunded(state, it) },
                coarseReason = { funded { collectHoleAndBoundAntecedents(state, xs) } },
                tightenBounds = { col, minSup, maxSup, sharedReason ->
                    tightenColumnBoundsFunded(state, paused, col, minSup, maxSup, sharedReason)
                },
                exclude = { col, values, sharedReason ->
                    excludeUnsupportedFunded(state, paused, col, values, sharedReason)
                },
            )
        }
        if (scratch.capacity <= TABLE_RETAINED_COLUMNS && scratch.allocatedWords <= TABLE_RETAINED_WORDS) {
            state.tableBitsetScratch = scratch
        }
        return ok
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private inline fun sweepBitsetSupports(
        state: PropagationState,
        s: TableStr2State,
        scratch: BitsetScratch,
        delta: Boolean,
        poll: () -> Unit,
        charge: (Long) -> Unit,
        rebuildLive: () -> Unit,
    ): Int {
        val domLo = scratch.domLo
        val domHi = scratch.domHi
        val sparseDomains = scratch.sparseDomains
        val supportBits = scratch.supportBits
        val remainingSupports = scratch.remainingSupports
        val activeCols = scratch.activeCols
        val checkCols = scratch.checkCols
        val hiArr = hi
        val hasIntervals = hiArr != null
        val checkAll = !s.started
        val recordDomains = s.index == null
        var activeCount = 0
        var checkCount = 0
        var hasSparse = false
        for (col in 0 until arity) {
            poll()
            val d = state.intDomains[xs[col]]
            if (recordDomains) s.recordSweepDomain(col, d)
            domLo[col] = d.min
            domHi[col] = d.max
            if (d.holeCount == 0L) {
                sparseDomains[col] = null
            } else {
                sparseDomains[col] = d
                hasSparse = true
            }
            if (!delta && (checkAll || s.baselineDomain(col) !== d)) {
                checkCols[checkCount++] = col
            }
            // A singleton column needs no support tracking: any surviving row supports its lone value.
            if (d.min != d.max) {
                scratch.resetColumn(col, d, hasIntervals)
                activeCols[activeCount++] = col
            }
        }
        if (!delta && checkCount == 0 && activeCount == 0) {
            if (hasSparse) sparseDomains.fill(null, 0, arity)
            scratch.lastSweepSupportVisits = 0L
            // Skipping the full scan saves the reads while preserving nominal per-row work debits.
            if (s.numValid > 0) charge((1L + 2L * arity) * s.numValid)
            rebuildLive()
            return if (s.numValid > 0) SWEEP_ALL_SUPPORTED else SWEEP_CONFLICT
        }
        val feasibleSkippedWork = if (delta) 0L else (arity - if (checkCount > 0) checkCount - 1 else 0).toLong()
        var supportVisits = 0L
        var retiredPruneWork = 0L
        var activeOrderChanged = false
        val anyValid = sweepRows(
            s = s,
            delta = delta,
            poll = poll,
            isFeasible = { row ->
                rowFeasibleBitset(row * arity, checkCols, checkCount, domLo, domHi, sparseDomains, poll, charge)
            },
        ) { row ->
            val startActive = activeCount
            if (startActive == 0) {
                charge(feasibleSkippedWork + arity.toLong())
                return@sweepRows
            }
            supportVisits += startActive
            val rowBase = row * arity
            var k = 0
            var polled = false
            if (hiArr == null) {
                while (k < activeCount) {
                    if (polled) poll() else polled = true
                    val col = activeCols[k]
                    val off = (tuples[rowBase + col] - domLo[col]).toInt()
                    val bits = requireNotNull(supportBits[col])
                    val word = off ushr 6
                    val mask = 1L shl (off and 63)
                    if (bits[word] and mask == 0L) {
                        bits[word] = bits[word] or mask
                        if (--remainingSupports[col] == 0) {
                            val last = --activeCount
                            if (k != last) {
                                activeCols[k] = activeCols[last]
                                activeOrderChanged = true
                            }
                            continue
                        }
                    }
                    k++
                }
            } else {
                while (k < activeCount) {
                    if (polled) poll() else polled = true
                    val col = activeCols[k]
                    val cell = rowBase + col
                    val lo = tuples[cell]
                    val hiC = hiArr[cell]
                    val colLo = domLo[col]
                    val colHi = domHi[col]
                    if (lo <= colLo && hiC >= colHi) {
                        val last = --activeCount
                        if (k != last) {
                            activeCols[k] = activeCols[last]
                            activeOrderChanged = true
                        }
                        continue
                    }
                    // Bits over non-domain offsets are harmless: the prune consults only in-domain positions.
                    val bits = requireNotNull(supportBits[col])
                    val first = (maxOf(lo, colLo) - colLo).toInt()
                    val lastBit = (minOf(hiC, colHi) - colLo).toInt()
                    if (first == lastBit) {
                        val word = first ushr 6
                        val mask = 1L shl (first and 63)
                        if (bits[word] and mask == 0L) {
                            bits[word] = bits[word] or mask
                            if (--remainingSupports[col] == 0) {
                                val colValues = sparseDomains[col]?.valueCount ?: (colHi - colLo + 1L)
                                retiredPruneWork += 2L + colValues
                                val last = --activeCount
                                if (k != last) {
                                    activeCols[k] = activeCols[last]
                                    activeOrderChanged = true
                                }
                                continue
                            }
                        }
                    } else {
                        val added = setBitRangeCount(bits, first, lastBit, poll)
                        if (added > 0) {
                            val rem = remainingSupports[col] - added
                            remainingSupports[col] = rem
                            if (rem == 0) {
                                val colValues = sparseDomains[col]?.valueCount ?: (colHi - colLo + 1L)
                                retiredPruneWork += 2L + colValues
                                val last = --activeCount
                                if (k != last) {
                                    activeCols[k] = activeCols[last]
                                    activeOrderChanged = true
                                }
                                continue
                            }
                        }
                    }
                    k++
                }
            }
            charge(feasibleSkippedWork + (arity - (startActive - 1)).toLong())
        }
        scratch.lastSweepSupportVisits = supportVisits
        if (hasSparse) sparseDomains.fill(null, 0, arity)
        if (!delta) rebuildLive()
        if (!anyValid) return SWEEP_CONFLICT
        if (activeCount == 0) {
            if (retiredPruneWork > 0L) charge(arity.toLong() + retiredPruneWork)
            return SWEEP_ALL_SUPPORTED
        }
        scratch.activeCount = activeCount
        scratch.activeOrderChanged = activeOrderChanged
        scratch.retiredPruneWork = retiredPruneWork
        return SWEEP_NEEDS_PRUNE
    }

    @Suppress("LongParameterList", "ReturnCount")
    private inline fun pruneBitsetColumns(
        state: PropagationState,
        scratch: BitsetScratch,
        poll: () -> Unit,
        charge: (Long) -> Unit,
        coarseReason: () -> IntArray?,
        tightenBounds: (Int, Long, Long, IntArray?) -> Boolean,
        exclude: (Int, LongArray, IntArray?) -> Boolean,
    ): Boolean {
        val domLo = scratch.domLo
        val domHi = scratch.domHi
        val supportBits = scratch.supportBits
        val activeCols = scratch.activeCols
        val activeCount = scratch.activeCount
        if (scratch.activeOrderChanged && activeCount > 1) {
            if (activeCount == 2) {
                if (activeCols[0] > activeCols[1]) {
                    val tmp = activeCols[0]
                    activeCols[0] = activeCols[1]
                    activeCols[1] = tmp
                }
            } else {
                activeCols.sort(0, activeCount)
            }
        }
        // Without undo logging no lazy reason is recorded, so one coarse sweep reason covers every deduction.
        val needsCoarse = state.currentLevel != 0 && !state.undoLogging
        val needsInterval = state.currentLevel != 0 && state.undoLogging && hi != null
        var coarse: IntArray? = UNCOMPUTED_COARSE
        val wordCounts = scratch.wordCounts
        val removeBuf = scratch.removeBuf
        var prevCol = -1
        for (k in 0 until activeCount) {
            val col = activeCols[k]
            val skipped = (col - prevCol - 1).toLong()
            if (skipped > 0L) charge(skipped)
            prevCol = col
            poll()
            val bits = requireNotNull(supportBits[col])
            val words = wordCounts[col]
            val firstSet = firstSetBit(bits, words, poll)
            if (firstSet < 0) return false
            val lastSet = lastSetBit(bits, words, poll)
            val colLo = domLo[col]
            val colHi = domHi[col]
            val minSup = colLo + firstSet
            val maxSup = colLo + lastSet
            val v = xs[col]
            var dom = state.intDomains[v]
            var sharedReason: IntArray? = null
            if (minSup > dom.min || maxSup < dom.max) {
                if (needsCoarse) {
                    if (coarse === UNCOMPUTED_COARSE) coarse = coarseReason()
                    sharedReason = coarse
                } else if (needsInterval) {
                    sharedReason = intervalReason(state, col)
                }
                if (!tightenBounds(col, minSup, maxSup, sharedReason)) return false
                dom = state.intDomains[v]
            }
            removeBuf.clear()
            dom.values.forEachValue { value ->
                poll()
                if (value in colLo..colHi) {
                    val off = (value - colLo).toInt()
                    if (((bits[off ushr 6] ushr (off and 63)) and 1L) == 0L) removeBuf.add(value)
                } else {
                    removeBuf.add(value)
                }
            }
            if (!removeBuf.isEmpty()) {
                if (sharedReason == null) {
                    if (needsCoarse) {
                        if (coarse === UNCOMPUTED_COARSE) coarse = coarseReason()
                        sharedReason = coarse
                    } else if (needsInterval) {
                        sharedReason = intervalReason(state, col)
                    }
                }
                if (!exclude(col, removeBuf.toLongArray(), sharedReason)) return false
            }
        }
        val trailing = (arity - 1 - prevCol).toLong()
        if (trailing > 0L) charge(trailing)
        if (scratch.retiredPruneWork > 0L) charge(scratch.retiredPruneWork)
        return true
    }

    // Visits every live row and swaps the others out of the valid prefix. False when no row is left.
    private inline fun sweepRows(
        s: TableStr2State,
        delta: Boolean,
        poll: () -> Unit,
        isFeasible: (row: Int) -> Boolean,
        visit: (row: Int) -> Unit,
    ): Boolean {
        val validTuples = s.validTuples
        val live = if (delta) requireNotNull(s.live) else null
        var numValid = s.numValid
        var i = 0
        while (i < numValid) {
            poll()
            val row = validTuples[i]
            val feasible = if (live != null) {
                live[row ushr 6] and (1L shl (row and 63)) != 0L
            } else {
                isFeasible(row)
            }
            if (feasible) {
                visit(row)
                i++
                continue
            }
            if (!delta) s.rejectRow(row)
            val last = numValid - 1
            if (i != last) {
                validTuples[i] = validTuples[last]
                validTuples[last] = row
            }
            numValid = last
        }
        // The sparse-set permutation restores every removed row when the prefix size is undone.
        s.numValid = numValid
        return numValid > 0
    }

    // Keeps wide supports compact: ground tables hash points, interval tables record clipped intervals without
    // enumerating their integers.
    private class WideSupports(
        arity: Int,
        hasIntervals: Boolean,
    ) {
        val domLo = LongArray(arity)
        val domHi = LongArray(arity)
        val minSup = LongArray(arity) { Long.MAX_VALUE }
        val maxSup = LongArray(arity) { Long.MIN_VALUE }
        val fullySupported = BooleanArray(arity)
        val ground = if (hasIntervals) null else arrayOfNulls<LongHashSet>(arity)
        val intervalLo = if (hasIntervals) arrayOfNulls<LongArrayList>(arity) else null
        val intervalHi = if (hasIntervals) arrayOfNulls<LongArrayList>(arity) else null

        inline fun initDomains(state: PropagationState, xs: IntArray, s: TableStr2State, poll: () -> Unit) {
            val recordDomains = s.index == null
            for (col in xs.indices) {
                poll()
                val d = state.intDomains[xs[col]]
                if (recordDomains) s.recordSweepDomain(col, d)
                domLo[col] = d.min
                domHi[col] = d.max
            }
        }

        fun addCell(col: Int, lo: Long, hi: Long) {
            if (fullySupported[col]) return
            val dLo = domLo[col]
            val dHi = domHi[col]
            if (lo <= dLo && hi >= dHi) {
                fullySupported[col] = true
                return
            }
            val a = maxOf(lo, dLo)
            val b = minOf(hi, dHi)
            if (a < minSup[col]) minSup[col] = a
            if (b > maxSup[col]) maxSup[col] = b
            val groundSets = ground
            if (groundSets != null) {
                val set = groundSets[col] ?: LongHashSet().also { groundSets[col] = it }
                set.add(a)
            } else {
                addInterval(col, a, b, dLo, dHi)
            }
        }

        private fun addInterval(col: Int, a: Long, b: Long, dLo: Long, dHi: Long) {
            val los = requireNotNull(intervalLo).let { arr -> arr[col] ?: LongArrayList().also { arr[col] = it } }
            val his = requireNotNull(intervalHi).let { arr -> arr[col] ?: LongArrayList().also { arr[col] = it } }
            val last = los.size - 1
            if (last >= 0 && los[last] <= a && (his[last] == Long.MAX_VALUE || a <= his[last] + 1L)) {
                if (b > his[last]) his[last] = b
                if (los[last] == dLo && his[last] == dHi) fullySupported[col] = true
            } else {
                los.add(a)
                his.add(b)
            }
        }

        inline fun collectUnsupported(col: Int, walkable: IntSpan, poll: () -> Unit): LongArrayList {
            val toRemove = LongArrayList()
            val groundSets = ground
            if (groundSets != null) {
                val sup = requireNotNull(groundSets[col])
                walkable.forEachValue { value ->
                    poll()
                    if (value !in sup) toRemove.add(value)
                }
                return toRemove
            }
            val los = requireNotNull(requireNotNull(intervalLo)[col])
            val his = requireNotNull(requireNotNull(intervalHi)[col])
            val survivors = mergeIntervals(los, his, poll)
            val mergedLo = survivors.lo
            val mergedHi = survivors.hi
            val count = mergedLo.size
            var idx = 0
            walkable.forEachValue { value ->
                poll()
                while (idx < count && mergedHi[idx] < value) {
                    poll()
                    idx++
                }
                if (idx >= count || value < mergedLo[idx]) toRemove.add(value)
            }
            return toRemove
        }
    }

    // Interval-keyed supports for columns outside Int range or too wide for a bitset.
    private fun propagateWide(state: PropagationState, s: TableStr2State): Boolean {
        val delta = s.beginSweep()
        return sweepWide(
            state = state,
            s = s,
            delta = delta,
            poll = { state.checkFiniteWork() },
            rebuildLive = { s.rebuildLive() },
            coarseReason = { collectHoleAndBoundAntecedents(state, xs) },
            tightenBounds = { col, minSup, maxSup, sharedReason ->
                tightenColumnBounds(state, col, minSup, maxSup, sharedReason)
            },
            exclude = { col, values, sharedReason -> excludeUnsupported(state, col, values, sharedReason) },
        )
    }

    private suspend fun SequenceScope<Boolean?>.propagateWideFunded(
        state: PropagationState,
        s: TableStr2State,
        paused: TablePausedSweep,
    ): Boolean {
        val delta = s.run { beginSweepFunded() }
        return sweepWide(
            state = state,
            s = s,
            delta = delta,
            poll = { funded { state.checkFiniteWork() } },
            rebuildLive = { s.run { rebuildLiveFunded() } },
            coarseReason = { funded { collectHoleAndBoundAntecedents(state, xs) } },
            tightenBounds = { col, minSup, maxSup, sharedReason ->
                tightenColumnBoundsFunded(state, paused, col, minSup, maxSup, sharedReason)
            },
            exclude = { col, values, sharedReason ->
                excludeUnsupportedFunded(state, paused, col, values, sharedReason)
            },
        )
    }

    @Suppress("LongParameterList", "ReturnCount")
    private inline fun sweepWide(
        state: PropagationState,
        s: TableStr2State,
        delta: Boolean,
        poll: () -> Unit,
        rebuildLive: () -> Unit,
        coarseReason: () -> IntArray?,
        tightenBounds: (Int, Long, Long, IntArray?) -> Boolean,
        exclude: (Int, LongArray, IntArray?) -> Boolean,
    ): Boolean {
        val supports = WideSupports(arity, hi != null)
        supports.initDomains(state, xs, s, poll)
        val anyValid = sweepRows(
            s = s,
            delta = delta,
            poll = poll,
            isFeasible = { row -> rowFeasible(state, row, poll) },
        ) { row ->
            for (col in 0 until arity) {
                poll()
                supports.addCell(col, cellLo(row, col), cellHi(row, col))
            }
        }
        if (!delta) rebuildLive()
        if (!anyValid) return false
        val needsCoarse = state.currentLevel != 0 && !state.undoLogging
        val needsInterval = state.currentLevel != 0 && state.undoLogging && hi != null
        var coarse: IntArray? = UNCOMPUTED_COARSE
        for (col in 0 until arity) {
            poll()
            if (supports.fullySupported[col]) continue
            // A valid row leaves every column at least one supported value.
            val v = xs[col]
            val minSup = supports.minSup[col]
            val maxSup = supports.maxSup[col]
            var dom = state.intDomains[v]
            var sharedReason: IntArray? = null
            if (minSup > dom.min || maxSup < dom.max) {
                if (needsCoarse) {
                    if (coarse === UNCOMPUTED_COARSE) coarse = coarseReason()
                    sharedReason = coarse
                } else if (needsInterval) {
                    sharedReason = intervalReason(state, col)
                }
                if (!tightenBounds(col, minSup, maxSup, sharedReason)) return false
                dom = state.intDomains[v]
            }
            // Skipping a column too large to walk is sound: removal runs once it narrows, and leaves are
            // singletons.
            val walkable = dom.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: continue
            val values = supports.collectUnsupported(col, walkable, poll)
            if (!values.isEmpty()) {
                if (sharedReason == null) {
                    if (needsCoarse) {
                        if (coarse === UNCOMPUTED_COARSE) coarse = coarseReason()
                        sharedReason = coarse
                    } else if (needsInterval) {
                        sharedReason = intervalReason(state, col)
                    }
                }
                if (!exclude(col, values.toLongArray(), sharedReason)) return false
            }
        }
        return true
    }

    private fun tightenColumnBounds(
        state: PropagationState,
        col: Int,
        minSup: Long,
        maxSup: Long,
        sharedReason: IntArray?,
    ): Boolean {
        val v = xs[col]
        val perValue = hi == null && state.currentLevel != 0 && state.undoLogging
        if (minSup > state.intDomains[v].min) {
            val reason = if (perValue) groundReason(state, col, LOWER, minSup) else sharedReason
            if (!state.tightenIntMin(v, minSup, reason)) return false
        }
        if (maxSup < state.intDomains[v].max) {
            val reason = if (perValue) groundReason(state, col, UPPER, maxSup) else sharedReason
            if (!state.tightenIntMax(v, maxSup, reason)) return false
        }
        return true
    }

    private suspend fun SequenceScope<Boolean?>.tightenColumnBoundsFunded(
        state: PropagationState,
        paused: TablePausedSweep,
        col: Int,
        minSup: Long,
        maxSup: Long,
        sharedReason: IntArray?,
    ): Boolean {
        val v = xs[col]
        val perValue = hi == null && state.currentLevel != 0 && state.undoLogging
        if (minSup > state.intDomains[v].min) {
            val reason = if (perValue) groundReason(state, col, LOWER, minSup) else sharedReason
            if (!commitMutation(state, paused, v) { state.tightenIntMin(v, minSup, reason) }) return false
        }
        if (maxSup < state.intDomains[v].max) {
            val reason = if (perValue) groundReason(state, col, UPPER, maxSup) else sharedReason
            if (!commitMutation(state, paused, v) { state.tightenIntMax(v, maxSup, reason) }) return false
        }
        return true
    }

    private suspend inline fun SequenceScope<Boolean?>.commitMutation(
        state: PropagationState,
        paused: TablePausedSweep,
        v: Int,
        mutation: () -> Boolean,
    ): Boolean = try {
        val ok = mutation()
        if (ok) paused.recordOwnDomain(v, state.intDomains[v])
        ok
    } catch (_: FinitePropagationInterrupted) {
        check(state.pendingFiniteMutation != null)
        paused.recordOwnDomain(v, state.intDomains[v])
        yield(null)
        true
    }

    private fun excludeUnsupported(
        state: PropagationState,
        col: Int,
        values: LongArray,
        sharedReason: IntArray?,
    ): Boolean {
        val v = xs[col]
        val d = state.intDomains[v]
        val perValue = hi == null && state.currentLevel != 0 && state.undoLogging
        // Repeated coordinates can expose an endpoint after another column has pruned the same variable.
        if (values.size == 1 || values.first() <= d.min || values.last() >= d.max) {
            for (value in values) {
                state.checkFiniteWork()
                val reason = if (perValue) groundReason(state, col, VALUE, value) else sharedReason
                if (!state.excludeIntValue(v, value, reason)) return false
            }
            return true
        }
        if (!perValue) {
            return state.excludeIntValues(v, values, sharedReason)
        }
        return state.excludeInteriorIntValues(v, values) { value -> groundReason(state, col, VALUE, value) }
    }

    private suspend fun SequenceScope<Boolean?>.excludeUnsupportedFunded(
        state: PropagationState,
        paused: TablePausedSweep,
        col: Int,
        values: LongArray,
        sharedReason: IntArray?,
    ): Boolean {
        val v = xs[col]
        val d = state.intDomains[v]
        val perValue = hi == null && state.currentLevel != 0 && state.undoLogging
        // Repeated coordinates can expose an endpoint after another column has pruned the same variable.
        if (values.size == 1 || values.first() <= d.min || values.last() >= d.max) {
            for (value in values) {
                funded { state.checkFiniteWork() }
                val reason = if (perValue) groundReason(state, col, VALUE, value) else sharedReason
                if (!commitMutation(state, paused, v) { state.excludeIntValue(v, value, reason) }) return false
            }
            return true
        }
        return excludeBatchFunded(state, paused, col, values, sharedReason, perValue)
    }

    private suspend fun SequenceScope<Boolean?>.excludeBatchFunded(
        state: PropagationState,
        paused: TablePausedSweep,
        col: Int,
        values: LongArray,
        sharedReason: IntArray?,
        perValueReasons: Boolean,
    ): Boolean {
        val v = xs[col]
        var offset = 0
        var batchSize = values.size
        while (offset < values.size) {
            val end = minOf(values.size, offset + batchSize)
            if (end - offset == 1) {
                funded { state.checkFiniteWork() }
                val value = values[offset]
                val reason = if (perValueReasons) groundReason(state, col, VALUE, value) else sharedReason
                if (!commitMutation(state, paused, v) { state.excludeIntValue(v, value, reason) }) return false
                offset = end
                continue
            }
            val slice = if (offset == 0 && end == values.size) values else values.copyOfRange(offset, end)
            val ok = try {
                if (perValueReasons) {
                    state.excludeInteriorIntValues(v, slice) { value -> groundReason(state, col, VALUE, value) }
                } else {
                    state.excludeIntValues(v, slice, sharedReason)
                }
            } catch (_: FinitePropagationInterrupted) {
                if (state.pendingFiniteMutation != null) {
                    paused.recordOwnDomain(v, state.intDomains[v])
                    offset = end
                } else if (batchSize > 1) {
                    batchSize = maxOf(1, batchSize ushr 1)
                }
                yield(null)
                continue
            }
            if (!ok) return false
            paused.recordOwnDomain(v, state.intDomains[v])
            offset = end
        }
        return true
    }

    private fun groundReason(state: PropagationState, col: Int, kind: Int, value: Long): IntArray {
        val out = state.lazyReasonSlots(GROUND_PAYLOAD_SIZE)
        out[LAZY_PAYLOAD] = col
        out[LAZY_PAYLOAD + 1] = kind
        putLong(out, LAZY_PAYLOAD + 2, value)
        return out
    }

    private fun intervalReason(state: PropagationState, col: Int): IntArray {
        val out = state.lazyReasonSlots(INTERVAL_PAYLOAD_SIZE)
        out[LAZY_PAYLOAD] = col
        return out
    }

    private companion object {
        const val UNKNOWN = -4
        const val UNRECORDED = -3
        const val CARVED_LATER = -2
        const val UNCITED = -1
        const val LOWER = 0
        const val UPPER = 1
        const val VALUE = 2
        const val GROUND_PAYLOAD_SIZE = 4
        const val INTERVAL_PAYLOAD_SIZE = 1
        const val SWEEP_CONFLICT = -1
        const val SWEEP_ALL_SUPPORTED = 0
        const val SWEEP_NEEDS_PRUNE = 1
        const val CELL_LIVE = 0
        const val CELL_COVERED = 1
        const val CELL_KILLED_LOWER = 2
        const val CELL_KILLED_UPPER = 3
        const val CELL_KILLED_INTERIOR = 4
        val UNCOMPUTED_COARSE = IntArray(0)
    }
}

// Marks a started table with no STR2 live set yet; the first fire that must sweep replaces it.
private object NoopStarted
