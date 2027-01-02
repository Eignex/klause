package com.eignex.klause.bnb

import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.bnb.buildBaseLpModel
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A split can send several quantities in the same proportions. Envelopes can send each one a
// different way. Fixing the proportions makes the remaining equations linear. The restricted LP
// lives outside the tree because neither its bound nor its infeasibility applies to other splits.
internal class SpatialProductCompletion(
    private val graph: SpatialExpressionGraph,
    private val context: LpFloatSolveContext,
    private val sink: SolveStatsSink,
    private val allowance: LpFloatAllowance?,
) {
    @Suppress("ReturnCount")
    fun propose(
        point: DoubleArray,
        tolerance: Double,
        stop: ExecutionControl,
        check: (DoubleArray) -> BnbIncumbentCheck.Feasible?,
    ): BnbIncumbentCheck.Feasible? {
        val center = DoubleArray(graph.numColumns) { Double.NaN }
        val target = DoubleArray(graph.numColumns)
        if (!collectSplits(point, center, target, stop)) return null
        val weights = DoubleArray(graph.numColumns) { Double.NaN }
        // Halve the move from the relaxed split towards equal shares until consecutive
        // trials differ by at most the source tolerance in every proportion.
        var step = 1.0
        while (!stop()) {
            var changed = false
            var withinBounds = true
            for (i in center.indices) {
                if (center[i].isNaN()) continue
                val value = step * center[i] + (1.0 - step) * target[i]
                if (value != weights[i]) changed = true
                weights[i] = value
                val col = graph.columns[i]
                if (value < col.lower || value > col.upper) withinBounds = false
            }
            if (!changed) break
            if (withinBounds) {
                val candidate = solve(weights, stop)
                if (candidate != null && !stop()) check(candidate)?.let { return it }
            }
            if (step == 0.0) break
            step = if (step <= tolerance) 0.0 else step * 0.5
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun collectSplits(
        point: DoubleArray,
        center: DoubleArray,
        target: DoubleArray,
        stop: ExecutionControl,
    ): Boolean {
        for (row in graph.linearRows) {
            if (stop()) return false
            if (row.lower != 1.0 || row.upper != 1.0 || row.coefficients.any { it != 1.0 }) continue
            if (row.columns.any { !graph.isNonlinearArgument[it] || graph.columns[it].lower < 0.0 }) continue
            val total = row.columns.sumOf { point[it].coerceIn(0.0, 1.0) }
            if (!total.isFinite()) return false
            for (col in row.columns) {
                if (!center[col].isNaN()) return false
                center[col] = 1.0 / row.columns.size
                target[col] = if (total > 0.0) point[col].coerceIn(0.0, 1.0) / total else center[col]
            }
        }
        return graph.ops.all { op ->
            op.operator == NonlinearOperator.Product && op.arguments.size == 2 &&
                op.arguments.any { center[it].isFinite() }
        }
    }

    private fun solve(weights: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val rows = graph.linearRows.toMutableList()
        for (op in graph.ops) {
            if (stop()) return null
            stop.charge(1L)
            val a = op.arguments[0]
            val b = op.arguments[1]
            val fixed = if (weights[a].isFinite()) a else b
            val free = if (fixed == a) b else a
            rows.add(
                SpatialLinearRow(
                    intArrayOf(op.result, free), doubleArrayOf(1.0, -weights[fixed]), lower = 0.0, upper = 0.0,
                ),
            )
        }
        val columns = graph.columns.mapIndexed { i, col ->
            val w = weights[i]
            if (w.isNaN()) {
                col
            } else {
                val bound = BigFraction.ofDouble(w)
                col.copy(lower = w, upper = w, exactLower = bound, exactUpper = bound)
            }
        }
        val fixed = SpatialExpressionGraph(columns, rows, emptyList(), graph.objective)
        val lp = fixed.buildBaseLpModel() ?: return null
        val solver = LpScopedSolver(
            initial = LpExactState(lp),
            cancellation = stop,
            context = context,
            pricing = LpPricingOptions(),
        )
        return solver.use {
            sink.lp.observeSolve()
            val solved = solver.solveFloat(token = stop, allowance = allowance)
            sink.lp.observeEngineCost(LpRoute.NODE, solver.lastMetrics)
            solved?.second?.primal?.takeIf { it.size >= graph.numColumns }?.copyOf(graph.numColumns)
        }
    }
}
