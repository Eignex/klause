package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl

internal class OpeningCrashQuality private constructor(val violations: Int, val gap: Double) {
    fun betterThan(other: OpeningCrashQuality): Boolean =
        if (violations == other.violations) gap < other.gap else violations < other.violations

    companion object {
        @Suppress("LongParameterList", "ReturnCount")
        fun project(
            view: LpScalingView,
            oldStatus: Array<VarStatus>,
            rhs: DoubleArray,
            attempt: CrashBasisAttempt,
            values: DoubleArray,
            tolerance: Double,
            cancellation: ExecutionControl,
            charge: (Long) -> Boolean,
            apply: (DoubleArray, Double, Int) -> Unit,
        ): OpeningCrashQuality? {
            val basis = attempt.basis ?: return null
            if (!charge(view.n.toLong() + 2L * view.m)) return null
            rhs.copyInto(values)
            for (column in 0 until view.n) {
                val next = basis.status[column]
                if (next == VarStatus.BASIC || next == oldStatus[column]) continue
                if (cancellation()) return null
                val delta = seat(view, column, oldStatus[column]) - seat(view, column, next)
                if (!delta.isFinite()) return null
                if (delta != 0.0) {
                    if (!charge(2L * (view.colPtr[column + 1] - view.colPtr[column]))) return null
                    apply(values, delta, column)
                }
            }
            // Earlier columns leave each later pivot row untouched, so that row can store its new basic value.
            for (index in attempt.pivotRows.lastIndex downTo 0) {
                if (cancellation()) return null
                val row = attempt.pivotRows[index]
                val column = basis.basicVars[row]
                if (!charge(3L * (view.colPtr[column + 1] - view.colPtr[column]) + 3L)) return null
                val logical = view.source.slackCol(row)
                val target = seat(view, logical, basis.status[logical])
                val coefficient = pivotCoefficient(view, column, row)
                if (coefficient == 0.0) return null
                val delta = (values[row] - target) / coefficient
                if (!delta.isFinite()) return null
                if (delta != 0.0) apply(values, -delta, column)
                values[row] = seat(view, column, oldStatus[column]) + delta
            }
            return measure(view, basis.basicVars, values, tolerance)
        }

        private fun pivotCoefficient(view: LpScalingView, column: Int, row: Int): Double {
            for (at in view.colPtr[column] until view.colPtr[column + 1]) {
                if (view.rowIdx[at] == row) return view.colVal[at]
            }
            return 0.0
        }

        private fun seat(view: LpScalingView, column: Int, status: VarStatus): Double = when (status) {
            VarStatus.AT_LOWER, VarStatus.FIXED -> view.lowerD(column)
            VarStatus.AT_UPPER -> view.upperD(column)
            VarStatus.BASIC, VarStatus.FREE -> 0.0
        }

        private fun measure(
            view: LpScalingView,
            headings: IntArray,
            values: DoubleArray,
            tolerance: Double,
        ): OpeningCrashQuality? {
            var count = 0
            var gap = 0.0
            for (row in headings.indices) {
                val column = headings[row]
                val value = values[row]
                if (!value.isFinite()) return null
                val below = if (view.source.hasFiniteLower(column)) view.lowerD(column) - value else 0.0
                val above = if (view.source.hasFiniteUpper(column)) value - view.upperD(column) else 0.0
                val violation = maxOf(below, above)
                if (violation > tolerance) {
                    count++
                    gap += violation
                }
            }
            return if (gap.isFinite()) OpeningCrashQuality(count, gap) else null
        }
    }
}
