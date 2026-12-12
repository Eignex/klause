package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpModel
import kotlin.math.abs

internal class FiniteChildRowPressure(val lower: Int, val upper: Int, val tied: Int, val uncertain: Int)

internal fun finiteChildRowPressure(
    model: LpModel,
    primal: DoubleArray,
    selected: Int,
    step: Double,
): FiniteChildRowPressure {
    val view = model.doubleView ?: return FiniteChildRowPressure(0, 0, 0, 1)
    if (selected !in 0 until model.n || primal.size != model.n) return FiniteChildRowPressure(0, 0, 0, 1)
    val incident = DoubleArray(model.m)
    model.forEachInColumnD(selected) { row, value -> incident[row] = value }
    val activity = DoubleArray(model.m)
    val magnitude = DoubleArray(model.m)
    for (column in 0 until model.n) {
        val coordinate = primal[column] - model.loShiftD(column)
        model.forEachInColumnD(column) { row, value ->
            if (incident[row] != 0.0) {
                val term = value * coordinate
                activity[row] += term
                magnitude[row] += abs(term)
            }
        }
    }

    var lower = 0
    var upper = 0
    var tied = 0
    var uncertain = 0
    for (row in incident.indices) {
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
        when {
            !difference.isFinite() -> uncertain++
            difference > 2.0 * tolerance -> upper++
            difference < -2.0 * tolerance -> lower++
            else -> tied++
        }
    }
    return FiniteChildRowPressure(lower, upper, tied, uncertain)
}
