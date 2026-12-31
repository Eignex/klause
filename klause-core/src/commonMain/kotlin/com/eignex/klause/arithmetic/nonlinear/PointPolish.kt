package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import kotlin.math.abs
import kotlin.math.max

// The model behind a polished point: its rows at a point, and how the work on them is paid for and stopped. Every
// charge comes before the poll that follows it. A model whose charges throw when the work runs out never reports
// stopped.
@InternalKlauseApi
interface PolishedModel {
    // The equations and violated inequalities at a point, or null when one has no finite value or slope there.
    fun linearize(point: DoubleArray): LinearizedSystem?

    // Pays for one damped trial or one objective step.
    fun chargeStep()

    // Pays for one conjugate-gradient iteration over a system with this many entries.
    fun chargeIteration(entries: Int)

    // Reads the stop without charging.
    fun stopped(): Boolean
}

@InternalKlauseApi
class PointPolishLimits(
    val maxRounds: Int,
    val maxIterations: Int,
    val requiredDecrease: Double,
    val lineSearchBacktracks: Int,
    val objectiveSteps: Int,
    val objectiveBacktracks: Int,
    val objectiveReprojRounds: Int,
)

// Newton steps that move every row and operator together onto the constraints, and objective descent along them.
@InternalKlauseApi
class PointPolish(
    private val model: PolishedModel,
    private val movable: BooleanArray,
    private val lower: DoubleArray,
    private val upper: DoubleArray,
    private val limits: PointPolishLimits,
) {
    // The last system the steps reach, or the initial one itself when no step approaches a solution.
    fun close(initial: LinearizedSystem): LinearizedSystem {
        var system = initial
        var rounds = 0
        while (system.error > POLISH_SETTLED && rounds++ < limits.maxRounds) system = advance(system) ?: break
        return system
    }

    // Slide along the active-constraint tangent nullspace to lower the linear objective, re-projecting onto
    // nonlinear equations after each backtracking trial step.
    fun descend(
        initial: LinearizedSystem,
        coefficients: DoubleArray,
        constant: Double,
        feasibleError: Double,
    ): LinearizedSystem {
        var current = initial
        var objective = affineValue(coefficients, constant, current.point)
        if (!objective.isFinite()) return current
        var step = 0
        while (step++ < limits.objectiveSteps && payStep()) {
            val direction = current.projectedDescentDirection(coefficients, lower, upper, model, limits.maxIterations)
                ?: break
            val maxStep = boundedStepLength(current.point, direction)
            if (maxStep <= 0.0) break
            val acceptBelow = objective - POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(objective))
            current = backtrackObjective(
                current, direction, maxStep, coefficients, constant, acceptBelow, feasibleError,
            ) ?: break
            objective = affineValue(coefficients, constant, current.point)
        }
        return current
    }

    private fun payStep(): Boolean {
        model.chargeStep()
        return !model.stopped()
    }

    // The share of the direction, at most one, that stays inside the bounds; zero for a negligible direction.
    private fun boundedStepLength(point: DoubleArray, direction: DoubleArray): Double {
        var maxStep = 1.0
        var norm = 0.0
        for (c in direction.indices) {
            val dc = direction[c]
            if (dc == 0.0) continue
            val ad = abs(dc)
            if (ad > norm) norm = ad
            if (dc < 0.0 && lower[c].isFinite()) {
                val limit = (point[c] - lower[c]).coerceAtLeast(0.0) / (-dc)
                if (limit < maxStep) maxStep = limit
            } else if (dc > 0.0 && upper[c].isFinite()) {
                val limit = (upper[c] - point[c]).coerceAtLeast(0.0) / dc
                if (limit < maxStep) maxStep = limit
            }
        }
        return if (norm <= POLISH_SETTLED) 0.0 else maxStep
    }

    @Suppress("LongParameterList")
    private fun backtrackObjective(
        current: LinearizedSystem,
        direction: DoubleArray,
        maxStep: Double,
        coefficients: DoubleArray,
        constant: Double,
        acceptBelow: Double,
        feasibleError: Double,
    ): LinearizedSystem? {
        var alpha = maxStep
        var backtrack = 0
        while (backtrack++ <= limits.objectiveBacktracks && payStep()) {
            var candidate = model.linearize(moved(current.point, direction, alpha))
            var round = 0
            while (candidate != null && candidate.error > feasibleError &&
                round++ < limits.objectiveReprojRounds && !model.stopped()
            ) {
                candidate = advance(candidate)
            }
            if (candidate != null && candidate.error <= max(feasibleError, current.error)) {
                val value = affineValue(coefficients, constant, candidate.point)
                if (value.isFinite() && value < acceptBelow) return candidate
            }
            alpha *= 0.5
        }
        return null
    }

    // One Newton step with bounded damped backtracking when a full step overshoots curved nonconvex constraints.
    private fun advance(system: LinearizedSystem): LinearizedSystem? {
        val change = system.leastChange(model, limits.maxIterations) ?: return null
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
        val required = limits.requiredDecrease * system.error
        model.linearize(stepped)?.takeIf { it.error <= required }?.let { return it }
        val constrained = if (anyClipped) system.leastChange(model, limits.maxIterations, clipped) else null
        if (constrained != null) {
            val projected = DoubleArray(constrained.size) { c -> bounded(c, system.point[c] + constrained[c]) }
            model.linearize(projected)?.takeIf { it.error <= required }?.let { return it }
        }
        return backtrackStep(system, constrained ?: change)
            ?: if (constrained != null) backtrackStep(system, change) else null
    }

    private fun backtrackStep(system: LinearizedSystem, direction: DoubleArray): LinearizedSystem? {
        var alpha = 0.5
        var step = 0
        while (step++ < limits.lineSearchBacktracks && payStep()) {
            val threshold = (1.0 - POLISH_DAMPED_DECREASE_FRACTION * alpha) * system.error
            model.linearize(moved(system.point, direction, alpha))?.takeIf { it.error <= threshold }?.let { return it }
            alpha *= 0.5
        }
        return null
    }

    private fun moved(point: DoubleArray, direction: DoubleArray, alpha: Double): DoubleArray =
        DoubleArray(point.size) { c -> bounded(c, point[c] + alpha * direction[c]) }

    private fun bounded(column: Int, value: Double): Double =
        if (movable[column]) value.coerceIn(lower[column], upper[column]) else value
}

@InternalKlauseApi
fun affineValue(coefficients: DoubleArray, constant: Double, point: DoubleArray): Double {
    var total = constant
    for (c in 0 until minOf(coefficients.size, point.size)) {
        val weight = coefficients[c]
        if (weight != 0.0) total += weight * point[c]
    }
    return total
}

// How far to each side of a coordinate its difference quotient reads the function.
@InternalKlauseApi
fun differenceWidth(at: Double): Double = POLISH_SLOPE_WIDTH * max(1.0, abs(at))

// Slope from the values one width to each side, one-sided when only one is finite, or NaN when neither is.
@InternalKlauseApi
fun differenceQuotient(below: Double, here: Double, above: Double, width: Double): Double = when {
    above.isFinite() && below.isFinite() -> (above - below) / (2.0 * width)
    above.isFinite() -> (above - here) / width
    below.isFinite() -> (here - below) / width
    else -> Double.NaN
}
