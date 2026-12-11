package com.eignex.klause.lp.engine

import kotlin.math.abs

internal class OpeningCrashPrediction private constructor(
    private val source: LpModel,
    private val basis: Basis,
    private val predicted: DoubleArray,
    val quality: Violation,
) {
    class Violation(val count: Int, val gap: Double)

    fun observe(
        owner: Int,
        view: LpScalingView,
        headings: IntArray,
        status: Array<VarStatus>,
        actual: DoubleArray,
        tolerance: Double,
    ) {
        val matches = source === view.source && basis.basicVars.contentEquals(headings) && basis.status.contentEquals(status)
        val actualQuality = violation(view, headings, actual, tolerance)
        val error = if (matches) actual.indices.maxOfOrNull { abs(actual[it] - predicted[it]) } else null
        println(
            "OPENING_ACTUAL owner=$owner matched=$matches absoluteError=$error " +
                "violations=${actualQuality.count} gap=${actualQuality.gap}",
        )
    }

    companion object {
        fun project(
            view: LpScalingView,
            oldStatus: Array<VarStatus>,
            rhs: DoubleArray,
            attempt: CrashBasisAttempt,
            tolerance: Double,
            apply: (DoubleArray, Double, Int) -> Unit,
        ): OpeningCrashPrediction? {
            val basis = attempt.basis ?: return null
            val logicals = rhs.copyOf()
            val structural = DoubleArray(view.m)
            for (column in 0 until view.n) {
                val next = basis.status[column]
                if (next == VarStatus.BASIC || next == oldStatus[column]) continue
                val delta = seat(view, column, oldStatus[column]) - seat(view, column, next)
                if (delta != 0.0) apply(logicals, delta, column)
            }
            for (row in attempt.pivotRows.reversed()) {
                val column = basis.basicVars[row]
                val logical = view.source.slackCol(row)
                val target = seat(view, logical, basis.status[logical])
                var coefficient = 0.0
                for (at in view.colPtr[column] until view.colPtr[column + 1]) {
                    if (view.rowIdx[at] == row) {
                        coefficient = view.colVal[at]
                        break
                    }
                }
                if (coefficient == 0.0) return null
                val delta = (logicals[row] - target) / coefficient
                if (!delta.isFinite()) return null
                structural[row] = seat(view, column, oldStatus[column]) + delta
                if (delta != 0.0) apply(logicals, -delta, column)
            }
            val predicted = DoubleArray(view.m) { row ->
                if (basis.basicVars[row] < view.n) structural[row] else logicals[row]
            }
            if (predicted.any { !it.isFinite() }) return null
            return OpeningCrashPrediction(view.source, basis, predicted, violation(view, basis.basicVars, predicted, tolerance))
        }

        private fun seat(view: LpScalingView, column: Int, status: VarStatus): Double = when (status) {
            VarStatus.AT_LOWER, VarStatus.FIXED -> view.lowerD(column)
            VarStatus.AT_UPPER -> view.upperD(column)
            VarStatus.BASIC, VarStatus.FREE -> 0.0
        }

        private fun violation(view: LpScalingView, headings: IntArray, values: DoubleArray, tolerance: Double): Violation {
            var count = 0
            var gap = 0.0
            for (row in headings.indices) {
                val column = headings[row]
                val value = values[row]
                val lower = if (view.source.hasFiniteLower(column)) view.lowerD(column) else Double.NEGATIVE_INFINITY
                val upper = if (view.source.hasFiniteUpper(column)) view.upperD(column) else Double.POSITIVE_INFINITY
                if (value < lower - tolerance || value > upper + tolerance) {
                    count++
                    gap += maxOf(lower - value, value - upper)
                }
            }
            return Violation(count, gap)
        }
    }
}
