package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ln
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class CheckedLogisticSourceRay(val base: LinearSourceWitness, val anchor: DoubleArray)

internal class NumericalLogisticRecession private constructor(
    private val source: QuadraticSourceProblem,
    private val functions: List<SourceLogisticFunction>,
    private val absolute: FloatInterval,
    private val relative: FloatInterval,
) {
    fun check(
        point: DoubleArray,
        direction: DoubleArray,
        checkBase: (DoubleArray) -> LinearSourceCheck,
        stop: ExecutionControl,
    ): CheckedLogisticSourceRay? {
        val linear = source.linearized
        for ((column, variable) in linear.variableValues.withIndex()) {
            stop.charge(1L)
            if (stop()) return null
            val step = direction[column]
            if ((step != 0.0 && variable.integer) ||
                (step < 0.0 && variable.lower != null) || (step > 0.0 && variable.upper != null)
            ) return null
        }
        val objective = checkNotNull(linear.objective)
        val objectiveSlope = slope(objective.termValues, direction, stop) ?: return null
        if ((objective.sense == ObjectiveSense.MAXIMIZE && objectiveSlope.lo <= 0.0) ||
            (objective.sense == ObjectiveSense.MINIMIZE && objectiveSlope.hi >= 0.0)
        ) return null

        val moving = ArrayList<SourceLogisticFunction>()
        for (function in functions) {
            stop.charge(1L)
            if (stop() || direction[function.result] != 0.0) return null
            if (direction[function.input] != 0.0) moving += function
        }
        if (moving.isEmpty()) return null

        checkAnchor(point, direction, moving, checkBase, stop)?.let { return it }
        // A relaxed point can place a nominally fixed result just outside its source band.
        val nominal = point.copyOf()
        var changed = false
        for (function in functions) {
            stop.charge(1L)
            if (stop()) return null
            val variable = linear.variableValues[function.result]
            val bound = variable.lower ?: continue
            if (variable.upper != bound || variable.integer) continue
            val value = bound.interval()?.lo ?: continue
            if (value == nominal[function.result]) continue
            nominal[function.result] = value
            changed = true
        }
        return if (changed) checkAnchor(nominal, direction, moving, checkBase, stop) else null
    }

    private fun checkAnchor(
        point: DoubleArray,
        direction: DoubleArray,
        moving: List<SourceLogisticFunction>,
        checkBase: (DoubleArray) -> LinearSourceCheck,
        stop: ExecutionControl,
    ): CheckedLogisticSourceRay? {
        val step = proposeStep(point, direction, moving, stop) ?: return null
        val anchor = DoubleArray(point.size) { column -> point[column] + step * direction[column] }
        stop.charge(anchor.size.toLong())
        if (stop() || anchor.any { !it.isFinite() }) return null
        val base = (checkBase(anchor) as? LinearSourceCheck.Accepted)?.witness ?: return null
        val values = base.values
        if (relative.hi > 0.0) {
            // Moving away from zero keeps each affine term's contribution to relative slack nondecreasing.
            for (column in direction.indices) {
                stop.charge(1L)
                val sign = values[column].signum()
                if (stop() || (direction[column] > 0.0 && sign < 0) || (direction[column] < 0.0 && sign > 0)) {
                    return null
                }
            }
        }
        for (row in source.linearized.rowValues) {
            stop.charge(1L)
            if (stop()) return null
            val guard = row.indicator
            if (guard != null && values[guard.column] != (if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO)) {
                continue
            }
            val drift = slope(row.termValues, direction, stop) ?: return null
            if ((row.lower != null && drift.lo < 0.0) || (row.upper != null && drift.hi > 0.0)) return null
        }
        for (function in moving) {
            val input = values[function.input].outwardInterval() ?: return null
            val result = values[function.result].outwardInterval() ?: return null
            if (!coversLogisticTail(input, result, direction[function.input] > 0.0, stop)) return null
        }
        return if (stop()) null else CheckedLogisticSourceRay(base, anchor)
    }

    private fun proposeStep(
        point: DoubleArray,
        direction: DoubleArray,
        moving: List<SourceLogisticFunction>,
        stop: ExecutionControl,
    ): Double? {
        var step = 0.0
        if (relative.hi > 0.0) {
            for ((column, rate) in direction.withIndex()) {
                stop.charge(1L)
                if (stop()) return null
                if (rate != 0.0) step = maxOf(step, (-point[column] / rate).nextUp())
            }
        }
        for (function in moving) {
            stop.charge(1L)
            if (stop()) return null
            val positive = direction[function.input] > 0.0
            val sign = if (positive) 1.0 else -1.0
            val limit = if (positive) 1.0 else 0.0
            val result = point[function.result]
            val offset = sign * (result - limit)
            val room = maxOf(absolute.lo - offset,
                (relative.lo * (abs(result) + limit) - offset) / (1.0 + relative.lo))
            if (room <= 0.0) return null
            // The margin is a proposal. Outward arithmetic checks the entire tail at the resulting anchor.
            val magnitude = maxOf(0.0, ln(4.0) - ln(room))
            step = maxOf(step, ((sign * magnitude - point[function.input]) / direction[function.input]).nextUp())
        }
        return step.takeIf { it.isFinite() }
    }

    private fun coversLogisticTail(
        input: FloatInterval,
        result: FloatInterval,
        positive: Boolean,
        stop: ExecutionControl,
    ): Boolean {
        val near = if (positive) input.lo else -input.hi
        if (near < 0.0) return false
        val limit = if (positive) 1.0 else 0.0
        val decay = numericalExponential(-near) { stop.charge(1L) }.upper.coerceAtMost(0.5)
        if (stop()) return false
        // Displacement from the asymptote keeps a small residual visible even when the image rounds to one.
        val offset = result.add(FloatInterval(-limit, -limit)) ?: return false
        val delta = if (positive) FloatInterval(0.0, decay) else FloatInterval(-decay, 0.0)
        val residual = offset.add(delta) ?: return false
        val distance = maxOf(abs(residual.lo), abs(residual.hi))
        if (distance <= absolute.lo) return true
        val resultMagnitude = if (0.0 in result) 0.0 else minOf(abs(result.lo), abs(result.hi))
        val expectedMagnitude = if (positive) (1.0 - decay).nextDown() else 0.0
        val scale = FloatInterval(resultMagnitude, resultMagnitude)
            .add(FloatInterval(expectedMagnitude, expectedMagnitude)) ?: return false
        return relative.outwardProduct(scale)?.let { distance <= it.lo } == true
    }

    companion object {
        fun prepare(source: QuadraticSourceProblem, stop: ExecutionControl): NumericalLogisticRecession? {
            val linear = source.linearized
            val tolerance = linear.semantics.effective.feasibilityTolerance ?: return null
            if (tolerance.isExact || linear.objective == null || linear.extensions.isNotEmpty() ||
                linear.variableValues.size != source.originalColumnCount || source.functionResults.isNotEmpty()
            ) return null
            val logistic = ArrayList<SourceLogisticFunction>()
            for (function in source.functions) {
                stop.charge(1L)
                if (stop() || function !is SourceLogisticFunction) return null
                logistic += function
            }
            if (logistic.isEmpty()) return null
            return NumericalLogisticRecession(source, logistic, tolerance.absolute.interval() ?: return null,
                tolerance.relative.interval() ?: return null)
        }
    }
}

private fun slope(terms: List<LinearSourceTerm>, direction: DoubleArray, stop: ExecutionControl): FloatInterval? {
    var sum = FloatInterval(0.0, 0.0)
    for (term in terms) {
        stop.charge(1L)
        if (stop()) return null
        val step = direction[term.column]
        if (step == 0.0) continue
        val coefficient = term.coefficient.interval() ?: return null
        val rate = when {
            coefficient.lo == -1.0 && coefficient.hi == -1.0 -> FloatInterval(-step, -step)
            step == -1.0 -> FloatInterval(-coefficient.hi, -coefficient.lo)
            else -> coefficient.outwardProduct(FloatInterval(step, step)) ?: return null
        }
        sum = sum.add(rate) ?: return null
    }
    return sum
}

// A representable singleton sum keeps its zero when opposite affine terms cancel.
private fun FloatInterval.add(other: FloatInterval): FloatInterval? {
    if (!isSingleton || !other.isSingleton) return outwardSum(other)
    val sum = lo + other.lo
    if (!sum.isFinite()) return null
    val part = sum - lo
    val error = (lo - (sum - part)) + (other.lo - part)
    if (!error.isFinite()) return outwardSum(other)
    return finiteFloatInterval(if (error < 0.0) sum.nextDown() else sum, if (error > 0.0) sum.nextUp() else sum)
}

private fun SemanticRational.interval(): FloatInterval? = BigFraction.of(numerator, denominator).outwardInterval()
