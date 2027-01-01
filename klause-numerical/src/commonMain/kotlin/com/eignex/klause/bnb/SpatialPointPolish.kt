package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.LinearizedSystem
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.POLISH_SETTLED
import com.eignex.klause.arithmetic.nonlinear.PointPolish
import com.eignex.klause.arithmetic.nonlinear.PointPolishLimits
import com.eignex.klause.arithmetic.nonlinear.PolishedModel
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.differenceQuotient
import com.eignex.klause.arithmetic.nonlinear.differenceWidth
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toInwardLowerDouble
import com.eignex.klause.util.numeric.toInwardUpperDouble
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.round

// An LP point satisfies the envelopes, not the operators, and near a solution the gap can stay above the source
// tolerance until the box is too narrow to split. Newton steps close it by moving every row and operator together,
// where repairing one at a time pushes the error into the next. The discrete columns stay at the integers next to them.
//
// The result is only a proposal: the caller checks it against the source model.
@InternalKlauseApi
class SpatialPointPolish(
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

    // A terminal product in a row can be differentiated in place. Its own coordinate would let the
    // step close the row by moving an auxiliary value independently of the factors that define it.
    private val products = arrayOfNulls<SpatialOpNode>(graph.numColumns)
    private val substitutions = buildList {
        // With rounded discrete choices the auxiliary variables let a step distribute inconsistent
        // residuals across the graph while finding a feasible continuous completion.
        if (graph.columns.any { it.kind != BnbColumnKind.REAL }) return@buildList
        for (op in graph.ops) {
            val result = op.result
            if (op.operator != NonlinearOperator.Product && op.operator != NonlinearOperator.Square) continue
            if (op.quotientDivisorArg >= 0) continue
            if (!movable[result] || graph.isNonlinearArgument[result] || graph.opsByColumn[result].size != 1) continue
            if (graph.rowsByColumn[result].isEmpty()) continue
            if ((graph.objective?.coefficients?.getOrNull(result) ?: 0.0) != 0.0) continue
            products[result] = op
            add(op)
        }
    }

    private var lastStart: DoubleArray? = null
    private var lastEvaluatedStart: DoubleArray? = null

    // The point the steps end at, or null when they do not approach one. A child often keeps its parent's LP point, and
    // the steps depend on nothing else, so a start that was just tried is not worth its work again.
    @Suppress("ReturnCount")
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
        val preProductChanged = applySubstitutions(from) ?: return null
        if (!preProductChanged && lastEvaluatedStart.contentEquals(from)) return null
        val effectiveStart = from.copyOf()
        val model = GraphModel(stop)
        val initial = model.linearize(from) ?: return null
        val feasibleError = max(tolerance, POLISH_SETTLED)
        val repaired = (preProductChanged || model.productChanged) && model.largestGap <= feasibleError
        val steps = PointPolish(model, movable, lower, upper, limits)
        var system = steps.close(initial)
        val obj = graph.objective
        if (obj != null && limits.objectiveSteps > 0 && !stop() && system.error <= feasibleError) {
            system = steps.descend(system, obj.coefficients, obj.constant, feasibleError)
        }
        if (!stop()) lastEvaluatedStart = effectiveStart
        return system.point.takeIf { (system !== initial || repaired) && !stop() }
    }

    // Recomputes substituted terminal products before linearization so a forward-repaired copy of the same point
    // hits the post-substitution deduplication cache without repeating Newton/CG work.
    private fun applySubstitutions(point: DoubleArray): Boolean? {
        var changed = false
        for (op in substitutions) {
            val result = op.result
            val value = point[op.arguments.first()] * point[op.arguments.last()]
            if (!value.isFinite()) return null
            if (point[result] != value) {
                changed = true
                point[result] = value
            }
        }
        return changed
    }

    private inner class GraphModel(private val stop: ExecutionControl) : PolishedModel {
        var productChanged = false
            private set
        var largestGap = 0.0
            private set

        // Trials are paid for by the operators they evaluate.
        override fun chargeStep() = Unit

        override fun chargeIteration(entries: Int) = stop.charge(1L + entries / POLISH_ENTRIES_PER_CHARGE)

        override fun stopped(): Boolean = stop()

        override fun linearize(point: DoubleArray): LinearizedSystem? {
            if (point.any { !it.isFinite() }) return null
            productChanged = false
            largestGap = 0.0
            val system = LinearizedSystem(point, movable, POLISH_INITIAL_ENTRIES)
            if (!substituteProducts(system)) return null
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
                if (products[op.result] == null && !addOperator(system, op)) return null
            }
            return system
        }

        private fun substituteProducts(system: LinearizedSystem): Boolean {
            val point = system.point
            for (op in substitutions) {
                val result = op.result
                if (stop.stoppedAfter()) return false
                val value = point[op.arguments.first()] * point[op.arguments.last()]
                if (!value.isFinite()) return false
                if (point[result] != value) productChanged = true
                point[result] = value
                if (value < lower[result] || value > upper[result]) {
                    addProduct(system, op, 1.0)
                    system.mergeRepeatedColumns()
                    finish(system, value.coerceIn(lower[result], upper[result]) - value)
                }
            }
            return true
        }

        private fun addRow(system: LinearizedSystem, row: SpatialLinearRow) {
            val point = system.point
            var sum = 0.0
            for (k in row.columns.indices) sum += row.coefficients[k] * point[row.columns[k]]
            val low = row.lower + if (row.strictLower) tolerance else 0.0
            val high = row.upper - if (row.strictUpper) tolerance else 0.0
            // An equality that holds stays in the system, or the step that closes another gap would break it.
            val target = if (sum < low || low == high) low else if (sum > high) high else return
            var expanded = false
            for (k in row.columns.indices) {
                val product = products[row.columns[k]]
                if (product == null) {
                    system.entry(row.columns[k], row.coefficients[k])
                } else {
                    addProduct(system, product, row.coefficients[k])
                    expanded = true
                }
            }
            if (expanded) system.mergeRepeatedColumns()
            val gap = target - sum
            val reportedGap = if (row.quotientDivisorCol >= 0) {
                val div = abs(point[row.quotientDivisorCol])
                if (div > 0.0 && div < 1.0) gap / div else gap
            } else {
                gap
            }
            finish(system, gap, reportedGap)
        }

        private fun addProduct(system: LinearizedSystem, op: SpatialOpNode, weight: Double) {
            val left = op.arguments.first()
            val right = op.arguments.last()
            system.entry(left, weight * system.point[right])
            system.entry(right, weight * system.point[left])
        }

        private fun addQuotientOperator(system: LinearizedSystem, op: SpatialOpNode): Boolean? {
            val point = system.point
            val divCol = op.quotientDivisorColumn
            val div = point[divCol]
            if (div == 0.0 || abs(div) >= 1.0) return null
            val numCol = op.result
            val quotCol = op.quotientResultColumn
            val here = point[numCol] / div
            val dNum = 1.0 / div
            val dDiv = -here / div
            if (!here.isFinite() || !dNum.isFinite() || !dDiv.isFinite()) return false
            if (movable[numCol]) system.entry(numCol, dNum)
            if (movable[divCol]) system.entry(divCol, dDiv)
            if (movable[quotCol]) system.entry(quotCol, -1.0)
            system.mergeRepeatedColumns()
            finish(system, point[quotCol] - here)
            return true
        }

        private fun addOperator(system: LinearizedSystem, op: SpatialOpNode): Boolean {
            if (op.isQuotientProduct) addQuotientOperator(system, op)?.let { return it }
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
        private fun finish(system: LinearizedSystem, gap: Double, reportedGap: Double = gap) {
            // A repaired start must also satisfy rows with no movable derivative, such as x^2 = -1 at zero.
            largestGap = max(largestGap, abs(reportedGap))
            val norm = system.rowNorm()
            // Without a movable column that weighs anything the row is for the caller's check to judge.
            if (norm == 0.0) system.dropRow() else system.closeRow(gap, norm)
        }
    }
}
