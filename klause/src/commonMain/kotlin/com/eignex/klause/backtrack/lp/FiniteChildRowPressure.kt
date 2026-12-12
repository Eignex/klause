package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal class FiniteChildRowPressure(
    val lower: Int,
    val upper: Int,
    val tied: Int,
    val uncertain: Int,
    val lowerRepair: Double = 0.0,
    val upperRepair: Double = 0.0,
)

internal class FiniteChildPriceSupport(val lower: Int, val upper: Int)

internal fun finiteChildPriceSupport(
    model: LpModel,
    duals: DoubleArray,
    selected: Int,
    cancelled: ExecutionControl,
): FiniteChildPriceSupport? {
    val view = model.doubleView ?: return FiniteChildPriceSupport(0, 0)
    if (selected !in 0 until model.n || duals.size != model.m) return FiniteChildPriceSupport(0, 0)
    var lower = 0
    var upper = 0
    model.forEachInColumnD(selected) { row, value ->
        if (cancelled()) return null
        val slack = model.slackCol(row)
        val price = duals[row]
        if (view.hasUpper[slack] && model.upperD(slack) <= 0.0) return@forEachInColumnD
        if (price > 0.0 && !view.hasUpper[slack]) return@forEachInColumnD
        // In A*x + s = b, a signed nonzero price prefers the associated slack endpoint.
        val contribution = price * value
        if (contribution.isFinite()) {
            if (contribution > 1e-8) upper++
            if (contribution < -1e-8) lower++
        }
    }
    return FiniteChildPriceSupport(lower, upper)
}

internal fun finiteChildRowPressure(
    model: LpModel,
    primal: DoubleArray,
    selected: Int,
    step: Double,
    cancelled: ExecutionControl,
): FiniteChildRowPressure? {
    val view = model.doubleView ?: return FiniteChildRowPressure(0, 0, 0, 1)
    if (selected !in 0 until model.n || primal.size != model.n) return FiniteChildRowPressure(0, 0, 0, 1)
    val incident = DoubleArray(model.m)
    model.forEachInColumnD(selected) { row, value -> incident[row] = value }
    val activity = DoubleArray(model.m)
    val magnitude = DoubleArray(model.m)
    val decrease = DoubleArray(model.m)
    val increase = DoubleArray(model.m)
    for (column in 0 until model.n) {
        if (cancelled()) return null
        val coordinate = primal[column] - model.loShiftD(column)
        val roomDown = if (model.hasFiniteLower(column)) maxOf(0.0, coordinate - model.lowerD(column))
        else Double.POSITIVE_INFINITY
        val roomUp = if (view.hasUpper[column]) maxOf(0.0, model.upperD(column) - coordinate)
        else Double.POSITIVE_INFINITY
        model.forEachInColumnD(column) { row, value ->
            if (incident[row] != 0.0) {
                val term = value * coordinate
                activity[row] += term
                magnitude[row] += abs(term)
                if (column != selected && value != 0.0) {
                    decrease[row] += abs(value) * if (value > 0.0) roomDown else roomUp
                    increase[row] += abs(value) * if (value > 0.0) roomUp else roomDown
                }
            }
        }
    }

    var lower = 0
    var upper = 0
    var tied = 0
    var uncertain = 0
    var lowerRepair = 0.0
    var upperRepair = 0.0
    for (row in incident.indices) {
        if (cancelled()) return null
        val coefficient = incident[row]
        if (coefficient == 0.0) continue
        val rhs = model.rhsD(row)
        val slack = rhs - activity[row]
        val slackColumn = model.slackCol(row)
        val upperBound = if (view.hasUpper[slackColumn]) model.upperD(slackColumn) else Double.POSITIVE_INFINITY
        val tolerance = maxOf(1e-7, (abs(rhs) + magnitude[row]) * 1e-12, abs(coefficient) * 1e-6)
        if (!slack.isFinite() || !tolerance.isFinite() || slack < -tolerance || slack > upperBound + tolerance) {
            uncertain++
            continue
        }

        // Equal displacement isolates the row's direction preference from the LP point's distance to each child.
        val change = coefficient * step
        val lowerViolation = maxOf(0.0, -(slack + change), slack + change - upperBound)
        val upperViolation = maxOf(0.0, -(slack - change), slack - change - upperBound)
        val difference = lowerViolation - upperViolation
        if (!difference.isFinite() || decrease[row].isNaN() || increase[row].isNaN()) {
            uncertain++
            continue
        }
        val lowerCapacity = if (slack + change < 0.0) decrease[row] else increase[row]
        val upperCapacity = if (slack - change < 0.0) decrease[row] else increase[row]
        lowerRepair = maxOf(lowerRepair, repairFraction(lowerViolation, lowerCapacity, tolerance))
        upperRepair = maxOf(upperRepair, repairFraction(upperViolation, upperCapacity, tolerance))
        when {
            difference > 2.0 * tolerance -> upper++
            difference < -2.0 * tolerance -> lower++
            else -> tied++
        }
    }
    return FiniteChildRowPressure(lower, upper, tied, uncertain, lowerRepair, upperRepair)
}

private fun repairFraction(violation: Double, capacity: Double, tolerance: Double): Double {
    if (violation <= tolerance) return 0.0
    if (capacity <= tolerance) return 1.0
    return minOf(1.0, violation / capacity)
}
