package com.eignex.klause.localsearch

import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.stats.LpRoute
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

// How far one real column can go when columns the score does not read make way for it, while the columns it does read
// stay. The LP reads the rows those columns share, as shifts from the walk's point, so the segment to its optimum
// stays inside every linear row. Computed reals enter at their slope. Its end is a proposal that the walk still checks.
internal class RealSegments(private val state: LocalSearchState, private val equations: RealEquations) {
    private val problem = state.problem
    private val context = LpSolveContext.forProblem(problem)

    // Segments of the current assignment by column and side, so repeated picks from one point solve each LP once.
    private val known = MutableIntIntMap()
    private val segments = ArrayList<PackedReals?>()
    private var revision = -1L

    // Shifts that move the column furthest up, or down, by at most limit; null when it cannot move or the LP does not
    // decide.
    fun reach(real: Int, up: Boolean, limit: Double): PackedReals? {
        if (revision != state.assignmentRevision) {
            revision = state.assignmentRevision
            known.clear()
            segments.clear()
        }
        val key = 2 * real + if (up) 1 else 0
        val index = known.getOrDefault(key, -1)
        if (index >= 0) return segments[index]
        val segment = solve(real, up, limit)
        known.put(key, segments.size)
        segments.add(segment)
        return segment
    }

    private fun solve(real: Int, up: Boolean, limit: Double): PackedReals? {
        val builder = LpBuilder()
        val columns = IntArrayList()
        val columnOf = MutableIntIntMap()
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
            return builder.addRealVar(lower, upper, cost).also {
                columnOf.put(r, it)
                columns.add(r)
            }
        }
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
            val ids = terms.toIntArray()
            when {
                lower == upper -> builder.addRealRow(ids, weights, Relation.EQ, lower)
                lower.isInfinite() -> builder.addRealRow(ids, weights, Relation.LE, upper)
                upper.isInfinite() -> builder.addRealRow(ids, weights, Relation.GE, lower)
                else -> builder.addRealRange(ids, weights, lower, upper)
            }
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
        val shifts = optimum(builder) ?: return null
        if (shifts[0] == 0.0 || !shifts.all { it.isFinite() }) return null
        return PackedReals(columns.toIntArray(), shifts)
    }

    private fun optimum(builder: LpBuilder): DoubleArray? {
        val sink = LpStatsSink(LpRoute.STANDALONE)
        // Under a tolerance the float optimum stands as it is; the walk checks the points it leads to.
        val accepts: (FloatLpResult) -> Boolean = { true }
        val certified = solveAndCertify(
            builder.build(Sense.MAXIMIZE),
            cancellation = state.probe.scoringControl,
            observer = sink.certificationObserver(LpRoute.STANDALONE),
            context = context,
            floatAccept = accepts.takeIf { context.numericalDeductions },
        )
        val stats = sink.snapshot()
        state.proposalWork += lpWorkToMoves(stats.standaloneWorkOps.sum + stats.componentWorkOps.sum)
        state.probe.pollScoring()
        certified.floatOptimum?.let { return it.primal }
        val exact = certified.exactPrimal ?: return null
        return DoubleArray(exact.size) { exact[it].toDouble() }
    }
}
