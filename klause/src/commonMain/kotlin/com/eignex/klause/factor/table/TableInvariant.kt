package com.eignex.klause.factor.table

import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.factor.table.internals.TableLsState
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.LOCAL_SEARCH_OPERATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchStepBatch
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.SteppedIntInvariant
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.jointParts
import com.eignex.klause.solution.Move
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.MutableIntObjectMap

internal class TableInvariant(
    private val xs: IntArray,
    private val tuples: LongArray,
    private val arity: Int,
    private val numTuples: Int,
    private val singleColumnByVar: IntIntMap,
    private val multiColumnsByVar: MutableIntObjectMap<IntArray>,
    private val hi: LongArray?,
    private val supportCache: TableGroupCache = TableGroupCache(arity, tuples, hi),
) : SteppedIntInvariant {

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        (state.refPayload[factorId] as TableLsState).minDist > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        (state.refPayload[factorId] as TableLsState).minDist

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val dist = IntArray(numTuples)
        for (row in 0 until numTuples) {
            var d = 0
            for (col in 0 until arity) {
                if (!tableCellContains(tuples, hi, arity, row, col, state.assignment.intValue(xs[col]))) d++
            }
            dist[row] = d
        }
        val indexedAliases = supportCache.supports {} != null && multiColumnsByVar.size > 0
        state.refPayload[factorId] = TableLsState(dist, arity, indexedAliases)
    }

    override fun initializeSteps(state: LocalSearchState, factorId: Int, work: WorkMeter?): Sequence<Unit> = sequence {
        val batch = LocalSearchStepBatch(work)
        val dist = IntArray(numTuples)
        for (row in 0 until numTuples) {
            var d = 0
            for (col in 0 until arity) {
                if (!tableCellContains(tuples, hi, arity, row, col, state.assignment.intValue(xs[col]))) d++
                if (batch.isFull()) yield(Unit)
            }
            dist[row] = d
            if (arity == 0 && batch.isFull()) yield(Unit)
        }
        val index = with(supportCache) { supportsSteps(batch) }
        val indexedAliases = index != null && multiColumnsByVar.size > 0
        state.refPayload[factorId] = with(TableLsState) {
            buildSteps(dist, arity, indexedAliases, batch)
        }
        batch.flush()
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val s = state.refPayload[factorId] as TableLsState
        for (row in s.closestRows(state::checkScoringWork)) {
            for (col in 0 until arity) {
                state.checkScoringWork()
                val cur = state.assignment.intValue(xs[col])
                if (tableCellContains(tuples, hi, arity, row, col, cur)) continue
                val target = cur.coerceIn(
                    tableCellLo(tuples, arity, row, col),
                    tableCellHi(tuples, hi, arity, row, col),
                )
                if (target != cur && target in state.rootDomains[xs[col]]) {
                    sink.addChannelingIntSet(state, xs[col], target)
                }
            }
            val parts = buildTupleMove(state, row) ?: continue
            if (parts.size > 1) queueTupleMove(state, parts, sink)
        }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (numTuples < 2 && hi == null) return
        attemptMoves(TABLE_STRUCTURED_JUMP_CAP, TABLE_JUMP_ATTEMPT_STRIDE) {
            val row = state.rng.nextInt(numTuples)
            val parts = buildTupleMove(state, row, randomize = true)
                ?: return@attemptMoves false
            if (parts.isEmpty()) return@attemptMoves false
            queueTupleMove(state, parts, sink)
        }
    }

    // Repeated occurrences must choose one value from the intersection of all their cells.
    private fun buildTupleMove(
        state: LocalSearchState,
        row: Int,
        randomize: Boolean = false,
    ): List<Move.IntSet>? {
        val parts = ArrayList<Move.IntSet>(arity)
        for (col in 0 until arity) {
            state.checkScoringWork()
            val v = xs[col]
            val repeated = if (singleColumnByVar[v] >= 0) null else multiColumnsByVar.getValue(v)
            if (repeated != null && repeated[0] != col) continue
            // An input move can rewrite a defined coordinate through its cone, outside the chosen row.
            if (state.invariants?.isDefinedInt(v) == true) return null
            val domain = state.rootDomains[v]
            var lo = maxOf(domain.min, tableCellLo(tuples, arity, row, col))
            var upper = minOf(domain.max, tableCellHi(tuples, hi, arity, row, col))
            if (repeated != null) for (i in 1 until repeated.size) {
                state.checkScoringWork()
                val other = repeated[i]
                lo = maxOf(lo, tableCellLo(tuples, arity, row, other))
                upper = minOf(upper, tableCellHi(tuples, hi, arity, row, other))
            }
            if (lo > upper) return null
            val first = domain.ceilingOrNull(lo)?.takeIf { it <= upper } ?: return null
            val current = state.assignment.intValue(v)
            val target = when {
                state.assumptions.isFrozenInt(v) -> {
                    if (current !in lo..upper || current !in domain) return null
                    current
                }
                randomize && first < upper -> {
                    val last = domain.floorOrNull(upper) ?: return null
                    domain.withMinAtLeast(first).withMaxAtMost(last).randomValue(state.rng)
                }
                current in lo..upper && current in domain -> current
                else -> first
            }
            if (current != target) parts.add(Move.IntSet(v, target))
        }
        return parts
    }

    private fun queueTupleMove(state: LocalSearchState, parts: List<Move.IntSet>, sink: MoveSink): Boolean {
        if (parts.isEmpty() || parts.any { !sink.allowsInt(it.varId) }) return false
        val before = sink.size
        // Counter-shifts must preserve the chosen support row, including its unchanged coordinates.
        sink.addCompound(jointParts(state, parts, held = xs, eligibility = sink))
        return sink.size > before
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        for (row in 0 until numTuples) {
            val parts = buildTupleMove(state, row) ?: continue
            for (part in parts) state.assignment.setInt(part.varId, part.newValue)
            return true
        }
        return false
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val s = state.refPayload[factorId] as TableLsState
        val old = state.assignment.intValue(intVar)
        if (old == newValue) return 0
        val before = s.minDist
        val index = supportCache.supports {}
        if (index == null) {
            return tableRescanForChange(
                s, tuples, arity, singleColumnByVar, multiColumnsByVar, hi, intVar, old, newValue,
                commit = false,
                poll = state::checkScoringWork,
            ) - before
        }
        val single = singleColumnByVar[intVar]
        val columns = if (single >= 0) intArrayOf(single) else multiColumnsByVar.getValue(intVar)
        s.beginProbe(columns.size, state::checkScoringWork)
        fun change(row: Int, delta: Int) {
            state.checkScoringWork()
            if (single >= 0) s.scoreProbeRow(row, delta) else s.addAliasChange(row, delta)
        }
        for (column in columns) {
            state.checkScoringWork()
            val posting = index.columns[column]
            posting.forEachRow(old, old, { change(it, 1) }, state::checkScoringWork)
            posting.forEachRow(newValue, newValue, { change(it, -1) }, state::checkScoringWork)
        }
        return s.probeMinimum(state::checkScoringWork) - before
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val s = state.refPayload[factorId] as TableLsState
        val newVal = state.assignment.intValue(intVar)
        if (newVal == oldValue) return
        val index = supportCache.supports {}
        if (index == null) {
            tableRescanForChange(
                s, tuples, arity, singleColumnByVar, multiColumnsByVar, hi, intVar, oldValue, newVal,
                commit = true,
            )
        } else {
            indexedChange(s, index, intVar, oldValue, newVal)
        }
    }

    private fun indexedChange(
        s: TableLsState,
        index: ExtensionalSupportIndex,
        intVar: Int,
        oldValue: Long,
        newValue: Long,
    ) {
        fun column(col: Int) {
            val posting = index.columns[col]
            posting.forEachRow(oldValue, oldValue, { row -> s.setDistance(row, s.dist[row] + 1) })
            posting.forEachRow(newValue, newValue, { row -> s.setDistance(row, s.dist[row] - 1) })
        }
        val col = singleColumnByVar[intVar]
        if (col >= 0) column(col) else for (position in multiColumnsByVar.getValue(intVar)) column(position)
    }

    override fun applyIntSetSteps(
        state: LocalSearchState,
        factorId: Int,
        intVar: Int,
        oldValue: Long,
    ): Sequence<Unit> = sequence {
        val s = state.refPayload[factorId] as TableLsState
        val newValue = state.assignment.intValue(intVar)
        if (newValue == oldValue) return@sequence
        val single = singleColumnByVar[intVar]
        val columns = if (single >= 0) intArrayOf(single) else multiColumnsByVar.getValue(intVar)
        val index = supportCache.supports {}
        if (index == null) {
            var work = 0
            for (row in 0 until numTuples) {
                var delta = 0
                for (column in columns) {
                    delta += cellDistanceChange(tuples, hi, row * arity + column, oldValue, newValue)
                    if (++work == LOCAL_SEARCH_OPERATION_BATCH) {
                        yield(Unit)
                        work = 0
                    }
                }
                s.setDistance(row, s.dist[row] + delta)
                if (row % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
            }
        } else {
            for (column in columns) {
                val posting = index.columns[column]
                yieldAll(posting.forEachRowSteps(oldValue, oldValue) { row -> s.setDistance(row, s.dist[row] + 1) })
                yieldAll(posting.forEachRowSteps(newValue, newValue) { row -> s.setDistance(row, s.dist[row] - 1) })
            }
        }
    }
}

@Suppress("NOTHING_TO_INLINE") // Keep both membership tests in the tuple scan's inner loop.
private inline fun cellDistanceChange(tuples: LongArray, hi: LongArray?, index: Int, old: Long, new: Long): Int {
    val lower = tuples[index]
    val upper = hi?.get(index) ?: lower
    return (if (new in lower..upper) 0 else 1) - (if (old in lower..upper) 0 else 1)
}

@Suppress("LongParameterList") // per-column rescan needs the full table view plus the interval bounds
private inline fun tableRescanForChange(
    s: TableLsState,
    tuples: LongArray,
    arity: Int,
    singleColumnByVar: IntIntMap,
    multiColumnsByVar: MutableIntObjectMap<IntArray>,
    hi: LongArray?,
    intVar: Int,
    oldV: Long,
    newV: Long,
    commit: Boolean,
    poll: () -> Unit = {},
): Int {
    val col = singleColumnByVar[intVar]
    return if (col >= 0) {
        s.rescan(commit) { row ->
            poll()
            s.dist[row] + cellDistanceChange(tuples, hi, row * arity + col, oldV, newV)
        }
    } else {
        val cols = multiColumnsByVar.getValue(intVar)
        s.rescan(commit) { row ->
            poll()
            var d = s.dist[row]
            for (c in cols) {
                poll()
                d += cellDistanceChange(tuples, hi, row * arity + c, oldV, newV)
            }
            d
        }
    }
}

internal fun tableCellLo(tuples: LongArray, arity: Int, row: Int, col: Int): Long = tuples[row * arity + col]
internal fun tableCellHi(tuples: LongArray, hi: LongArray?, arity: Int, row: Int, col: Int): Long =
    hi?.get(row * arity + col) ?: tuples[row * arity + col]

internal fun tableCellContains(
    tuples: LongArray,
    hi: LongArray?,
    arity: Int,
    row: Int,
    col: Int,
    value: Long,
): Boolean = value in tableCellLo(tuples, arity, row, col)..tableCellHi(tuples, hi, arity, row, col)

internal fun tableColumnMaps(xs: IntArray, arity: Int): Pair<IntIntMap, MutableIntObjectMap<IntArray>> {
    val occ = MutableIntObjectMap<IntArrayList>()
    for (c in 0 until arity) occ.getOrPut(xs[c]) { IntArrayList() }.add(c)
    val singleKeys = IntArrayList()
    val singleVals = IntArrayList()
    val multi = MutableIntObjectMap<IntArray>()
    occ.forEach { v, cols ->
        if (cols.size == 1) {
            singleKeys.add(v)
            singleVals.add(cols[0])
        } else {
            multi.put(v, cols.toIntArray())
        }
    }
    return Pair(
        IntIntMap.build(singleKeys.toIntArray(), singleVals.toIntArray(), absent = -1),
        multi,
    )
}
