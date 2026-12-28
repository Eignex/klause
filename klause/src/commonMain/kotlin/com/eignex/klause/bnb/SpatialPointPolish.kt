package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toInwardLowerDouble
import com.eignex.klause.util.toInwardUpperDouble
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
    private val lineSearchBacktracks = tuning.polishLineSearchBacktracks
    private val objectiveSteps = tuning.polishObjectiveSteps
    private val objectiveBacktracks = tuning.polishObjectiveBacktracks
    private val objectiveReprojRounds = tuning.polishObjectiveReprojRounds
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
        val obj = graph.objective
        if (obj != null && objectiveSteps > 0 && !stop() && system.error <= max(tolerance, POLISH_SETTLED)) {
            system = descendObjective(system, obj, stop)
        }
        return system.point.takeIf { system !== initial && !stop() }
    }

    // Slide along the active-constraint tangent nullspace to lower the linear objective, re-projecting onto
    // nonlinear equations after each backtracking trial step.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun descendObjective(initial: System, obj: SpatialObjective, stop: ExecutionControl): System {
        var current = initial
        var currentObj = obj.evaluateNumerical(current.point)
        if (!currentObj.isFinite()) return current
        val feasLimit = max(tolerance, POLISH_SETTLED)
        var stepCount = 0
        while (stepCount++ < objectiveSteps && !stop()) {
            val dir = current.projectedDescentDirection(obj, stop) ?: break
            var maxStep = 1.0
            var dirNorm = 0.0
            for (c in dir.indices) {
                val dc = dir[c]
                if (dc == 0.0) continue
                val ad = abs(dc)
                if (ad > dirNorm) dirNorm = ad
                if (dc < 0.0 && lower[c].isFinite()) {
                    val room = (current.point[c] - lower[c]).coerceAtLeast(0.0)
                    val lim = room / (-dc)
                    if (lim < maxStep) maxStep = lim
                } else if (dc > 0.0 && upper[c].isFinite()) {
                    val room = (upper[c] - current.point[c]).coerceAtLeast(0.0)
                    val lim = room / dc
                    if (lim < maxStep) maxStep = lim
                }
            }
            if (dirNorm <= POLISH_SETTLED || maxStep <= 0.0) break
            var alpha = maxStep
            var accepted: System? = null
            var acceptedObj = currentObj
            val minImprove = POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(currentObj))
            var bt = 0
            while (bt++ <= objectiveBacktracks && !stop()) {
                val trial = DoubleArray(current.point.size) { c -> bounded(c, current.point[c] + alpha * dir[c]) }
                var candidate = linearize(trial, stop)
                var reproj = 0
                while (candidate != null && candidate.error > feasLimit &&
                    reproj++ < objectiveReprojRounds && !stop()
                ) {
                    candidate = advance(candidate, stop)
                }
                if (candidate != null && candidate.error <= max(feasLimit, current.error)) {
                    val candObj = obj.evaluateNumerical(candidate.point)
                    if (candObj.isFinite() && candObj < currentObj - minImprove) {
                        accepted = candidate
                        acceptedObj = candObj
                        break
                    }
                }
                alpha *= 0.5
            }
            val next = accepted ?: break
            current = next
            currentObj = acceptedObj
        }
        return current
    }

    // One Newton step with bounded damped backtracking when a full step overshoots curved nonconvex constraints.
    @Suppress("ReturnCount")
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
        if (moved != null) return moved
        val constrained = if (anyClipped) system.leastChange(stop, clipped) else null
        if (constrained != null) {
            val projected = DoubleArray(constrained.size) { bounded(it, system.point[it] + constrained[it]) }
            linearize(projected, stop)?.takeIf { it.error <= requiredDecrease * system.error }?.let { return it }
        }
        return backtrackStep(system, constrained ?: change, stop)
            ?: if (constrained != null) backtrackStep(system, change, stop) else null
    }

    private fun backtrackStep(system: System, direction: DoubleArray, stop: ExecutionControl): System? {
        var alpha = 0.5
        var accepted: System? = null
        var step = 0
        while (step++ < lineSearchBacktracks && accepted == null && !stop()) {
            val trial = DoubleArray(direction.size) { c -> bounded(c, system.point[c] + alpha * direction[c]) }
            val threshold = (1.0 - POLISH_DAMPED_DECREASE_FRACTION * alpha) * system.error
            accepted = linearize(trial, stop)?.takeIf { it.error <= threshold }
            alpha *= 0.5
        }
        return accepted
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
        private var slopes = DoubleArray(POLISH_INITIAL_ENTRIES)
        private var columns = IntArray(slopes.size)
        private var entries = 0
        private var gaps = DoubleArray(POLISH_INITIAL_ROWS)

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
            val analytic = NonlinearFunctionTable.analyticGradientNumerical(op.operator, arguments, here)
            if (analytic != null) {
                for (k in arguments.indices) {
                    if (!movable[op.arguments[k]]) continue
                    entry(op.arguments[k], analytic[k])
                }
            } else {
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
            }
            entry(op.result, -1.0)
            finish(point[op.result] - here)
            return true
        }

        private fun entry(column: Int, slope: Double) {
            if (slope == 0.0 || !movable[column]) return
            if (entries == slopes.size) {
                slopes = slopes.copyOf(2 * entries)
                columns = columns.copyOf(slopes.size)
            }
            slopes[entries] = slope * scale[column]
            columns[entries] = column
            entries++
        }

        private fun finish(gap: Double) {
            val from = starts[starts.size - 1]
            var norm = 0.0
            for (k in from until entries) norm += slopes[k] * slopes[k]
            norm = sqrt(norm)
            // Without a movable column the row is for the caller's check to judge.
            if (norm == 0.0) return
            for (k in from until entries) slopes[k] /= norm
            val row = starts.size - 1
            if (row == gaps.size) gaps = gaps.copyOf(2 * gaps.size)
            gaps[row] = gap / norm
            error = max(error, abs(gaps[row]))
            starts.add(entries)
        }

        // The smallest change that closes the gaps to first order, by conjugate gradients on the normal equations.
        fun leastChange(stop: ExecutionControl, frozen: BooleanArray? = null): DoubleArray? =
            leastChangeScaled(gaps.copyOf(starts.size - 1), stop, frozen)?.also { change ->
                for (c in change.indices) {
                    change[c] *= scale[c]
                    if (!change[c].isFinite()) return null
                }
            }

        // Negative objective gradient projected onto the tangent nullspace of active constraints `J * d = 0`.
        @Suppress("ReturnCount")
        fun projectedDescentDirection(obj: SpatialObjective, stop: ExecutionControl): DoubleArray? {
            val n = scale.size
            val frozen = BooleanArray(n)
            val negGrad = DoubleArray(n)
            var hasFree = false
            val coeffLimit = minOf(n, obj.coefficients.size)
            for (c in 0 until n) {
                if (!movable[c]) {
                    frozen[c] = true
                    continue
                }
                val g = if (c < coeffLimit) obj.coefficients[c] * scale[c] else 0.0
                if ((point[c] <= lower[c] && g > 0.0) || (point[c] >= upper[c] && g < 0.0)) {
                    frozen[c] = true
                    continue
                }
                if (g != 0.0) {
                    negGrad[c] = -g
                    hasFree = true
                }
            }
            if (!hasFree) return null
            val rows = starts.size - 1
            val projectedScaled = if (rows == 0) {
                negGrad
            } else {
                val rhs = DoubleArray(rows)
                multiply(negGrad) { row, value -> rhs[row] = value }
                val correction = leastChangeScaled(rhs, stop, frozen) ?: return null
                DoubleArray(n) { c -> if (frozen[c]) 0.0 else negGrad[c] - correction[c] }
            }
            var normSq = 0.0
            var directional = 0.0
            for (c in 0 until n) {
                val pc = projectedScaled[c]
                if (!pc.isFinite()) return null
                normSq += pc * pc
                if (c < coeffLimit && !frozen[c]) directional += obj.coefficients[c] * scale[c] * pc
            }
            if (normSq <= POLISH_SETTLED * POLISH_SETTLED || directional >= 0.0) return null
            val norm = sqrt(normSq)
            return DoubleArray(n) { c -> (projectedScaled[c] / norm) * scale[c] }
        }

        private fun leastChangeScaled(
            rhs: DoubleArray,
            stop: ExecutionControl,
            frozen: BooleanArray? = null,
        ): DoubleArray? {
            val rows = rhs.size
            val change = DoubleArray(scale.size)
            val residual = rhs
            val gradient = DoubleArray(scale.size)
            accumulateTranspose(residual, frozen, gradient)
            val direction = gradient.copyOf()
            val image = DoubleArray(rows)
            var energy = gradient.squared()
            val settled = energy * POLISH_GRADIENT_DECREASE * POLISH_GRADIENT_DECREASE
            for (iteration in 0 until minOf(rows, maxIterations)) {
                if (energy <= settled) break
                stop.charge(1L + entries / POLISH_ENTRIES_PER_CHARGE)
                if (stop()) return null
                var curvature = 0.0
                multiply(direction) { row, value ->
                    image[row] = value
                    curvature += value * value
                }
                if (curvature == 0.0) break
                val length = energy / curvature
                for (c in change.indices) change[c] += length * direction[c]
                for (r in residual.indices) residual[r] -= length * image[r]
                gradient.fill(0.0)
                accumulateTranspose(residual, frozen, gradient)
                val nextEnergy = gradient.squared()
                val carried = nextEnergy / energy
                for (c in direction.indices) direction[c] = gradient[c] + carried * direction[c]
                energy = nextEnergy
            }
            for (c in change.indices) if (!change[c].isFinite()) return null
            return change
        }

        private inline fun multiply(vector: DoubleArray, emit: (Int, Double) -> Unit) {
            for (row in 0 until starts.size - 1) {
                var sum = 0.0
                for (k in starts[row] until starts[row + 1]) sum += slopes[k] * vector[columns[k]]
                emit(row, sum)
            }
        }

        private fun accumulateTranspose(vector: DoubleArray, frozen: BooleanArray?, out: DoubleArray) {
            for (row in vector.indices) {
                for (k in starts[row] until starts[row + 1]) {
                    val col = columns[k]
                    if (frozen == null || !frozen[col]) out[col] += slopes[k] * vector[row]
                }
            }
        }

        private fun DoubleArray.squared(): Double {
            var sum = 0.0
            for (v in this) sum += v * v
            return sum
        }
    }
}
