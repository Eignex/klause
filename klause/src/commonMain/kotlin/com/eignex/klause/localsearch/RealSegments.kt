package com.eignex.klause.localsearch

import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.search.ContinuousShiftLpSolver
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

// How far one real column can go when columns the score does not read make way for it, while the columns it does read
// stay. The LP reads the rows those columns share, as shifts from the walk's point, so the segment to its optimum
// stays inside every linear row. Computed reals enter at their slope. Its end is a proposal that the walk still checks.
internal class RealSegments(private val state: LocalSearchState, private val equations: RealEquations) {
    private val problem = state.problem
    private val solver: ContinuousShiftLpSolver? = state.continuousSupport?.createShiftSolver(problem)

    // Segments of the current assignment by column and side, so repeated picks from one point solve each LP once.
    private val known = MutableIntIntMap()
    private val segments = ArrayList<PackedReals?>()
    private var revision = -1L

    // Shifts that move the column furthest up, or down, by at most limit; null when it cannot move or the LP does not
    // decide.
    fun reach(real: Int, up: Boolean, limit: Double): PackedReals? {
        if (solver == null) return null
        if (revision != state.assignmentRevision) {
            revision = state.assignmentRevision
            known.clear()
            segments.clear()
        }
        val key = 2 * real + if (up) 1 else 0
        val index = known.getOrDefault(key, -1)
        if (index >= 0) return segments[index]
        val segment = solve(solver, real, up, limit)
        known.put(key, segments.size)
        segments.add(segment)
        return segment
    }

    private fun solve(solver: ContinuousShiftLpSolver, real: Int, up: Boolean, limit: Double): PackedReals? {
        val columns = IntArrayList()
        val columnOf = MutableIntIntMap()
        var colLower = DoubleArray(8)
        var colUpper = DoubleArray(8)
        var colCost = DoubleArray(8)
        fun column(r: Int): Int {
            val existing = columnOf.getOrDefault(r, -1)
            if (existing >= 0 || (r != real && equations.isHeld(r))) return existing
            val value = state.assignment.realValue(r)
            var lower = minOf(0.0, problem.realLower[r] - value)
            var upper = maxOf(0.0, problem.realUpper[r] - value)
            var cost = 0.0
            if (r == real) {
                lower = if (up) 0.0 else maxOf(lower, -limit)
                upper = if (up) minOf(upper, limit) else 0.0
                cost = if (up) 1.0 else -1.0
            }
            val id = columns.size
            if (id == colLower.size) {
                val cap = colLower.size * 2
                colLower = colLower.copyOf(cap)
                colUpper = colUpper.copyOf(cap)
                colCost = colCost.copyOf(cap)
            }
            colLower[id] = lower
            colUpper[id] = upper
            colCost[id] = cost
            columnOf.put(r, id)
            columns.add(r)
            return id
        }
        val rowIndices = ArrayList<IntArray>()
        val rowWeights = ArrayList<DoubleArray>()
        var rowLower = DoubleArray(8)
        var rowUpper = DoubleArray(8)
        val terms = IntArrayList()
        val source = IntArrayList()
        fun addRow(reals: IntArray, rates: DoubleArray, lower: Double, upper: Double): Boolean {
            terms.clear()
            source.clear()
            for (i in reals.indices) {
                val term = column(reals[i])
                if (term < 0) continue
                terms.add(term)
                source.add(i)
            }
            val weights = DoubleArray(source.size) { rates[source[it]] }
            if (weights.any { !it.isFinite() }) return false
            val rowId = rowIndices.size
            if (rowId == rowLower.size) {
                val cap = rowLower.size * 2
                rowLower = rowLower.copyOf(cap)
                rowUpper = rowUpper.copyOf(cap)
            }
            rowIndices.add(terms.toIntArray())
            rowWeights.add(weights)
            rowLower[rowId] = lower
            rowUpper[rowId] = upper
            return true
        }
        column(real)
        val seen = IntHashSet()
        var next = 0
        while (next < columns.size) {
            for (factorId in state.projection.realOccurrences[columns[next++]]) {
                if (!seen.add(factorId)) continue
                state.checkScoringWork()
                val function = equations.computedBy(factorId)
                val stated = if (function != null) {
                    val reals = function.operands + function.result
                    val weights = DoubleArray(reals.size)
                    function.forEachSlope(state) { k, s -> weights[k] = -s }
                    weights[reals.size - 1] = 1.0
                    addRow(reals, weights, 0.0, 0.0)
                } else {
                    val row = equations.rowOf(factorId) ?: continue
                    val rise = row.room(state, factorId, rising = true)
                    val fall = row.room(state, factorId, rising = false)
                    if (rise.isInfinite() && fall.isInfinite()) continue
                    addRow(row.realColumns, row.realWeights, -fall, rise)
                }
                if (!stated) return null
            }
        }
        val numCols = columns.size
        val numRows = rowIndices.size
        val result = solver.maximizeShift(
            lower = colLower.copyOf(numCols),
            upper = colUpper.copyOf(numCols),
            cost = colCost.copyOf(numCols),
            rowIndices = rowIndices.toTypedArray(),
            rowWeights = rowWeights.toTypedArray(),
            rowLower = rowLower.copyOf(numRows),
            rowUpper = rowUpper.copyOf(numRows),
            cancellation = state.probe.scoringControl,
        )
        state.proposalWork += lpWorkToMoves(result.workOps)
        state.probe.pollScoring()
        val shifts = result.primal ?: return null
        if (shifts[0] == 0.0 || !shifts.all { it.isFinite() }) return null
        return PackedReals(columns.toIntArray(), shifts)
    }
}
