package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.beforeDiffnEnd
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal class BoxPackingInvariant(private val boxes: BoxPacking) : Invariant {
    private val dimensions = boxes.dimensions
    private val origins = boxes.origins
    private val lengths = boxes.lengths
    private val rows = MutableIntObjectMap<IntArrayList>()

    init {
        fun record(variable: Int, row: Int) {
            val affected = rows.getOrPut(variable) { IntArrayList() }
            if (affected.isEmpty() || affected[affected.size - 1] != row) affected.add(row)
        }
        for (cell in origins.indices) {
            record(origins[cell], cell / dimensions)
            record(lengths[cell], cell / dimensions)
        }
    }

    private fun overlaps(state: LocalSearchState, i: Int, j: Int, variable: Int = -1, value: Long = 0L): Boolean {
        fun read(id: Int) = if (id == variable) value else state.assignment.intValue(id)
        for (axis in 0 until dimensions) {
            state.checkScoringWork()
            val a = i * dimensions + axis
            val b = j * dimensions + axis
            val first = read(lengths[a])
            val second = read(lengths[b])
            if (boxes.nonStrict && (first == 0L || second == 0L)) return false
            val x = read(origins[a])
            val y = read(origins[b])
            if (!beforeDiffnEnd(y, x, first) || !beforeDiffnEnd(x, y, second)) return false
        }
        return true
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var count = 0L
        for (i in 0 until boxes.n) {
            for (j in i + 1 until boxes.n) if (overlaps(state, i, j)) count++
        }
        state.longPayload[factorId] = count
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.longPayload[factorId] > 0L

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(state.longPayload[factorId], state.violationSoftCap)

    // The affected rows are sorted. Skip any pair visited from an earlier affected row,
    // including when a single variable occurs on both sides and on several axes.
    private fun delta(state: LocalSearchState, variable: Int, value: Long): Long {
        val affected = rows[variable] ?: return 0L
        var change = 0L
        for (index in 0 until affected.size) {
            val i = affected[index]
            var earlier = 0
            for (j in 0 until boxes.n) {
                if (earlier < index && j == affected[earlier]) {
                    earlier++
                    continue
                }
                if (i == j) continue
                if (overlaps(state, i, j)) change--
                if (overlaps(state, i, j, variable, value)) change++
            }
        }
        return change
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val before = state.longPayload[factorId]
        return state.violationChange(before, before + delta(state, intVar, newValue))
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        state.longPayload[factorId] -= delta(state, intVar, oldValue)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val start = state.rng.nextInt(boxes.n)
        for (offset in 0 until boxes.n) {
            val i = (start + offset) % boxes.n
            for (j in i + 1 until boxes.n) {
                if (!overlaps(state, i, j)) continue
                val before = sink.size
                for (axis in 0 until dimensions) {
                    state.checkScoringWork()
                    val a = i * dimensions + axis
                    val b = j * dimensions + axis
                    proposeOrder(state, sink, a, b)
                    proposeOrder(state, sink, b, a)
                }
                if (sink.size > before) return
            }
        }
    }

    private fun proposeOrder(state: LocalSearchState, sink: MoveSink, a: Int, b: Int) {
        val x = origins[a]
        val y = origins[b]
        val side = lengths[a]
        val left = state.assignment.intValue(x)
        val right = state.assignment.intValue(y)
        val size = state.assignment.intValue(side)
        val domains = state.rootDomains
        if (x != y) {
            val earlier = subExactOrNull(right, size)?.let { domains[x].floorOrNull(it) }
            val later = addExactOrNull(left, size)?.let { domains[y].ceilingOrNull(it) }
            if (earlier != null) sink.addChannelingIntSet(state, x, earlier)
            if (later != null) sink.addChannelingIntSet(state, y, later)
        }
        subExactOrNull(right, left)?.let { domains[side].floorOrNull(it) }?.let {
            sink.addChannelingIntSet(state, side, it)
        }
        if (boxes.nonStrict && 0L in domains[side]) sink.addChannelingIntSet(state, side, 0L)
    }
}
