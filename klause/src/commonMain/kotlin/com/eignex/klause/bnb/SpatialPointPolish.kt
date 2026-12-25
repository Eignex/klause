package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.round
import kotlin.math.sqrt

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
    private val maxRounds = tuning.polishMaxRounds
    private val maxIterations = tuning.polishMaxIterations
    private val requiredDecrease = tuning.polishRequiredDecrease
    private val gradientDecrease = tuning.polishGradientDecrease
    private val initialEntries = tuning.polishInitialEntries
    private val initialRows = tuning.polishInitialRows
    private val entriesPerCharge = tuning.polishEntriesPerCharge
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
            if (graph.columns[it].kind == BnbColumnKind.REAL) bounded(it, start[it]) else round(start[it])
        }
        val initial = linearize(from, stop) ?: return null
        var system = initial
        var rounds = 0
        while (system.error > POLISH_SETTLED && rounds++ < maxRounds) system = advance(system, stop) ?: break
        return system.point.takeIf { system !== initial && !stop() }
    }

    // One Newton step, or null when it does not bring the point clearly closer.
    private fun advance(system: System, stop: ExecutionControl): System? {
        val change = system.leastChange(stop) ?: return null
        val clipped = BooleanArray(change.size)
        var anyClipped = false
        val stepped = DoubleArray(change.size) { c ->
            val raw = system.point[c] + change[c]
            val clamped = bounded(c, raw)
            if (clamped != raw) {
                clipped[c] = true
                anyClipped = true
            }
            clamped
        }
        val moved = linearize(stepped, stop)?.takeIf { it.error <= requiredDecrease * system.error }
        return moved ?: if (!anyClipped) {
            null
        } else {
            system.leastChange(stop, clipped)?.let { constrained ->
                val projected = DoubleArray(constrained.size) { bounded(it, system.point[it] + constrained[it]) }
                linearize(projected, stop)?.takeIf { it.error <= requiredDecrease * system.error }
            }
        }
    }

    private fun bounded(column: Int, value: Double): Double =
        if (movable[column]) value.coerceIn(lower[column], upper[column]) else value

    // The equations and violated inequalities at a point, or null when one has no finite value or slope there.
    private fun linearize(point: DoubleArray, stop: ExecutionControl): System? {
        if (point.any { !it.isFinite() }) return null
        val system = System(point)
        for (row in graph.linearRows) {
            if (stop()) return null
            system.add(row)
        }
        for (guarded in graph.guardedRows) {
            if (stop()) return null
            if ((point[guarded.activatorColumn] >= 0.5) == guarded.activeWhenTrue) system.add(guarded.row)
        }
        for (op in graph.ops) {
            if (stop()) return null
            if (!system.add(op, stop)) return null
        }
        return system
    }

    // Rows are scaled to unit norm over columns measured in their own magnitude, so that a step weighs a change in a
    // coordinate against its size and a residual is a relative one.
    private inner class System(val point: DoubleArray) {
        private val scale = DoubleArray(point.size) { if (movable[it]) max(1.0, abs(point[it])) else 0.0 }
        private val starts = IntArrayList().apply { add(0) }
        private val columns = IntArrayList()
        private var slopes = DoubleArray(initialEntries)
        private var gaps = DoubleArray(initialRows)

        var error = 0.0
            private set

        fun add(row: SpatialLinearRow) {
            var sum = 0.0
            for (k in row.columns.indices) sum += row.coefficients[k] * point[row.columns[k]]
            val low = row.lower + if (row.strictLower) tolerance else 0.0
            val high = row.upper - if (row.strictUpper) tolerance else 0.0
            // An equality that holds stays in the system, or the step that closes another gap would break it.
            val target = if (sum < low || low == high) low else if (sum > high) high else return
            for (k in row.columns.indices) entry(row.columns[k], row.coefficients[k])
            finish(target - sum)
        }

        fun add(op: SpatialOpNode, stop: ExecutionControl): Boolean {
            val arguments = DoubleArray(op.arguments.size) { point[op.arguments[it]] }
            fun value(): Double {
                val image = NonlinearFunctionTable.forwardNumerical(
                    op.operator, List(arguments.size) { RealBox.point(arguments[it]) },
                ) { stop.charge(1L) }
                return if (image.isBounded) image.midpoint() else Double.NaN
            }
            val here = value()
            if (!here.isFinite()) return false
            for (k in arguments.indices) {
                if (!movable[op.arguments[k]]) continue
                val at = arguments[k]
                val width = POLISH_SLOPE_WIDTH * max(1.0, abs(at))
                arguments[k] = at + width
                val above = value()
                arguments[k] = at - width
                val below = value()
                arguments[k] = at
                val slope = when {
                    above.isFinite() && below.isFinite() -> (above - below) / (2.0 * width)
                    above.isFinite() -> (above - here) / width
                    below.isFinite() -> (here - below) / width
                    else -> return false
                }
                entry(op.arguments[k], slope)
            }
            entry(op.result, -1.0)
            finish(point[op.result] - here)
            return true
        }

        private fun entry(column: Int, slope: Double) {
            if (slope == 0.0 || !movable[column]) return
            if (columns.size == slopes.size) slopes = slopes.copyOf(2 * slopes.size)
            slopes[columns.size] = slope * scale[column]
            columns.add(column)
        }

        private fun finish(gap: Double) {
            val from = starts[starts.size - 1]
            var norm = 0.0
            for (k in from until columns.size) norm += slopes[k] * slopes[k]
            norm = sqrt(norm)
            // Without a movable column the row is for the caller's check to judge.
            if (norm == 0.0) return
            for (k in from until columns.size) slopes[k] /= norm
            val row = starts.size - 1
            if (row == gaps.size) gaps = gaps.copyOf(2 * gaps.size)
            gaps[row] = gap / norm
            error = max(error, abs(gaps[row]))
            starts.add(columns.size)
        }

        // The smallest change that closes the gaps to first order, by conjugate gradients on the normal equations.
        fun leastChange(stop: ExecutionControl, frozen: BooleanArray? = null): DoubleArray? {
            val rows = starts.size - 1
            val change = DoubleArray(scale.size)
            val residual = gaps.copyOf(rows)
            val gradient = transposed(residual, frozen)
            val direction = gradient.copyOf()
            var energy = gradient.squared()
            val settled = energy * gradientDecrease * gradientDecrease
            for (iteration in 0 until minOf(rows, maxIterations)) {
                if (energy <= settled) break
                stop.charge(1L + columns.size / entriesPerCharge)
                if (stop()) return null
                val image = applied(direction, rows)
                val curvature = image.squared()
                if (curvature == 0.0) break
                val length = energy / curvature
                for (c in change.indices) change[c] += length * direction[c]
                for (r in residual.indices) residual[r] -= length * image[r]
                val next = transposed(residual, frozen)
                val nextEnergy = next.squared()
                val carried = nextEnergy / energy
                for (c in direction.indices) direction[c] = next[c] + carried * direction[c]
                energy = nextEnergy
            }
            for (c in change.indices) {
                change[c] *= scale[c]
                if (!change[c].isFinite()) return null
            }
            return change
        }

        private fun applied(vector: DoubleArray, rows: Int) = DoubleArray(rows) { row ->
            var sum = 0.0
            for (k in starts[row] until starts[row + 1]) sum += slopes[k] * vector[columns[k]]
            sum
        }

        private fun transposed(vector: DoubleArray, frozen: BooleanArray? = null): DoubleArray {
            val out = DoubleArray(scale.size)
            for (row in vector.indices) {
                for (k in starts[row] until starts[row + 1]) {
                    val col = columns[k]
                    if (frozen == null || !frozen[col]) out[col] += slopes[k] * vector[row]
                }
            }
            return out
        }

        private fun DoubleArray.squared(): Double {
            var sum = 0.0
            for (v in this) sum += v * v
            return sum
        }
    }
}
