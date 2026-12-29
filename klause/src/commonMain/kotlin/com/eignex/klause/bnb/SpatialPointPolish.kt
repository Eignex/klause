package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.LinearizedSystem
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.POLISH_SETTLED
import com.eignex.klause.arithmetic.nonlinear.PointPolish
import com.eignex.klause.arithmetic.nonlinear.PointPolishLimits
import com.eignex.klause.arithmetic.nonlinear.PolishedModel
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.differenceQuotient
import com.eignex.klause.arithmetic.nonlinear.differenceWidth
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toInwardLowerDouble
import com.eignex.klause.util.toInwardUpperDouble
import kotlin.math.max
import kotlin.math.round

// An LP point satisfies the envelopes, not the operators, and near a solution the gap can stay above the source
// tolerance until the box is too narrow to split. Newton steps close it by moving every row and operator together,
// where repairing one at a time pushes the error into the next. The discrete columns stay at the integers next to them.
//
// The result is only a proposal: the caller checks it against the source model.
internal class SpatialPointPolish(
    private val graph: SpatialExpressionGraph,
    private val tolerance: Double,
    tuning: BnbTuning = BnbTuning.DEFAULT,
) {
    private val limits = PointPolishLimits(
        maxRounds = tuning.polishMaxRounds,
        maxIterations = tuning.polishMaxIterations,
        requiredDecrease = tuning.polishRequiredDecrease,
        lineSearchBacktracks = tuning.polishLineSearchBacktracks,
        objectiveSteps = tuning.polishObjectiveSteps,
        objectiveBacktracks = tuning.polishObjectiveBacktracks,
        objectiveReprojRounds = tuning.polishObjectiveReprojRounds,
    )
    private val lower = DoubleArray(graph.numColumns) {
        graph.columns[it].exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY
    }
    private val upper = DoubleArray(graph.numColumns) {
        graph.columns[it].exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY
    }
    private val movable = BooleanArray(graph.numColumns) {
        graph.columns[it].kind == BnbColumnKind.REAL && lower[it] < upper[it]
    }

    private var lastStart: DoubleArray? = null

    // The point the steps end at, or null when they do not approach one. A child often keeps its parent's LP point, and
    // the steps depend on nothing else, so a start that was just tried is not worth its work again.
    fun polish(start: DoubleArray, stop: ExecutionControl): DoubleArray? {
        if (lastStart.contentEquals(start)) return null
        lastStart = start.copyOf()
        val from = DoubleArray(graph.numColumns) {
            when {
                graph.columns[it].kind != BnbColumnKind.REAL -> round(start[it])
                movable[it] -> start[it].coerceIn(lower[it], upper[it])
                else -> start[it]
            }
        }
        val model = GraphModel(stop)
        val initial = model.linearize(from) ?: return null
        val steps = PointPolish(model, movable, lower, upper, limits)
        var system = steps.close(initial)
        val obj = graph.objective
        val feasibleError = max(tolerance, POLISH_SETTLED)
        if (obj != null && limits.objectiveSteps > 0 && !stop() && system.error <= feasibleError) {
            system = steps.descend(system, obj.coefficients, obj.constant, feasibleError)
        }
        return system.point.takeIf { system !== initial && !stop() }
    }

    private inner class GraphModel(private val stop: ExecutionControl) : PolishedModel {
        // Trials are paid for by the operators they evaluate.
        override fun chargeStep() = Unit

        override fun chargeIteration(entries: Int) = stop.charge(1L + entries / POLISH_ENTRIES_PER_CHARGE)

        override fun stopped(): Boolean = stop()

        override fun linearize(point: DoubleArray): LinearizedSystem? {
            if (point.any { !it.isFinite() }) return null
            val system = LinearizedSystem(point, movable, POLISH_INITIAL_ENTRIES)
            for (row in graph.linearRows) {
                if (stop()) return null
                addRow(system, row)
            }
            for (guarded in graph.guardedRows) {
                if (stop()) return null
                if ((point[guarded.activatorColumn] >= 0.5) == guarded.activeWhenTrue) addRow(system, guarded.row)
            }
            for (op in graph.ops) {
                if (stop()) return null
                if (!addOperator(system, op)) return null
            }
            return system
        }

        private fun addRow(system: LinearizedSystem, row: SpatialLinearRow) {
            val point = system.point
            var sum = 0.0
            for (k in row.columns.indices) sum += row.coefficients[k] * point[row.columns[k]]
            val low = row.lower + if (row.strictLower) tolerance else 0.0
            val high = row.upper - if (row.strictUpper) tolerance else 0.0
            // An equality that holds stays in the system, or the step that closes another gap would break it.
            val target = if (sum < low || low == high) low else if (sum > high) high else return
            for (k in row.columns.indices) system.entry(row.columns[k], row.coefficients[k])
            finish(system, target - sum)
        }

        private fun addOperator(system: LinearizedSystem, op: SpatialOpNode): Boolean {
            val point = system.point
            val arguments = DoubleArray(op.arguments.size) { point[op.arguments[it]] }
            fun value(): Double {
                val image = NonlinearFunctionTable.forwardNumerical(
                    op.operator, List(arguments.size) { RealBox.point(arguments[it]) },
                ) { stop.charge(1L) }
                return if (image.isBounded) image.midpoint() else Double.NaN
            }
            val here = value()
            if (!here.isFinite()) return false
            val analytic = NonlinearFunctionTable.analyticGradientNumerical(op.operator, arguments, here)
            for (k in arguments.indices) {
                if (!movable[op.arguments[k]]) continue
                if (analytic != null) {
                    system.entry(op.arguments[k], analytic[k])
                    continue
                }
                val at = arguments[k]
                val width = differenceWidth(at)
                arguments[k] = at + width
                val above = value()
                arguments[k] = at - width
                val below = value()
                arguments[k] = at
                val slope = differenceQuotient(below, here, above, width)
                if (slope.isNaN()) return false
                system.entry(op.arguments[k], slope)
            }
            system.entry(op.result, -1.0)
            finish(system, point[op.result] - here)
            return true
        }

        // Entries on a repeated column, such as both arguments of `max(x, x)`, are weighed apart in the norm.
        private fun finish(system: LinearizedSystem, gap: Double) {
            val norm = system.rowNorm()
            // Without a movable column the row is for the caller's check to judge.
            // FIXME: entries too small to square leave a zero norm too, and stay open to join the next row.
            if (norm != 0.0) system.closeRow(gap, norm)
        }
    }
}
