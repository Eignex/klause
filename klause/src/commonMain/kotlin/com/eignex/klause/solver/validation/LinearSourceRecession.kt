package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.lp.engine.UNIT_ROUNDOFF
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

// Whether `direction`, in declaration order, is a ray of the original source through the accepted `base` along
// which the original objective strictly improves. Every coefficient is read exactly. A moved column has no bound on
// the side it moves to, and every row whose indicator guard holds at `base`, and every unguarded row, keeps its
// slope on its bounded sides, whether or not the row is tight at `base`. So no residual of `base` grows while every
// moved term's magnitude eventually does: the ray's tail stays accepted under the same tolerance. An integer column
// moves only by a whole step, so every whole multiple of the ray keeps the base's integrality. Indicator guards stay
// fixed, so the set of enforced rows holds along the ray. `withinRounding` reads a row slope within the rounding of
// its binary64 sum as level: tolerance semantics take the engine's reading of its rows, and a ray the engine computed
// in binary64 levels a decimal row only to that rounding.
internal fun checkLinearSourceRecession(
    base: LinearSourceWitness,
    direction: List<BigFraction>,
    stop: ExecutionControl,
    withinRounding: Boolean = false,
): Boolean {
    val quadratic = base.quadraticSource
    if (quadratic != null && quadratic.linearized.variableValues.size > quadratic.originalColumnCount) return false
    val source = quadratic?.takeIf { it.hasAffineForm }?.linearized ?: base.source
    val objective = source.objective ?: return false
    if (direction.size != source.variableValues.size || stop()) return false
    val poll = Poll(stop)
    for ((index, variable) in source.variableValues.withIndex()) {
        if (poll()) return false
        val step = direction[index]
        val sign = step.signum()
        val blocking = if (sign < 0) variable.lower else variable.upper
        if (sign != 0 && (blocking != null || (variable.integer && step.den != BIG_ONE))) return false
    }
    val values = base.values
    for (row in source.rowValues) {
        if (poll()) return false
        val guard = row.indicator
        if (guard != null && !direction[guard.column].isZero) return false
        if (!row.enforcedAt(values)) continue
        val slope = slope(row.termValues, direction, poll) ?: return false
        val sign = if (withinRounding) slope.roundedSign() else slope.value.signum()
        if ((row.lower != null && sign < 0) || (row.upper != null && sign > 0)) return false
    }
    if (!source.extensionsPermitRecession(values, direction, stop)) return false
    val tolerance = source.semantics.effective.feasibilityTolerance
    for (function in quadratic?.functions.orEmpty()) {
        val permits = when (function) {
            is SourceEuclideanNorm -> function.permitsRecession(direction, tolerance, stop)
            is SourcePolynomialFunction -> function.permitsRecession(values, direction, tolerance, stop)
            is SourceRationalPower -> function.permitsRecession(values, direction, tolerance, stop)
            is SourceExponentialFunction ->
                direction[function.result].isZero &&
                    (function.base == BigFraction.ONE || direction[function.input].isZero)
            is SourceLogarithmFunction, is SourceLogisticFunction, is SourceCircularFunction ->
                direction[function.input].isZero && direction[function.result].isZero
        }
        if (!permits) return false
    }
    val improvement = slope(objective.termValues, direction, poll)?.value?.signum() ?: return false
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) improvement > 0 else improvement < 0
    return improves && !stop()
}

// A row's slope along a ray, with the magnitudes and count of the products it sums.
private class Slope(val value: BigFraction, val magnitude: BigFraction, val terms: Int) {
    fun roundedSign(): Int {
        val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return value.signum())
        return if (value.magnitude() <= rounding) 0 else value.signum()
    }
}

// A row is enforced when it is unguarded or its indicator guard holds; tightness at the point does not matter.
private fun LinearSourceRow.enforcedAt(values: List<BigFraction>): Boolean {
    val guard = indicator ?: return true
    return values[guard.column] == if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
}

private fun slope(terms: List<LinearSourceTerm>, direction: List<BigFraction>, poll: Poll): Slope? {
    var slope = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var moving = 0
    for (term in terms) {
        if (poll()) return null
        val step = direction[term.column]
        if (step.isZero) continue
        val rate = term.coefficient.fraction() * step
        slope += rate
        magnitude += rate.magnitude()
        moving++
    }
    return Slope(slope, magnitude, moving)
}

private class Poll(private val stop: ExecutionControl) {
    private var visits = 0

    operator fun invoke(): Boolean {
        stop.charge(1L)
        return ++visits % RECESSION_POLL_BATCH == 0 && stop()
    }
}

private const val RECESSION_POLL_BATCH = 64

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
