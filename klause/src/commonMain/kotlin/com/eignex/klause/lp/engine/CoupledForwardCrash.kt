package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.LongHashSet
import kotlin.math.abs

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
internal fun completeForwardCrashBasis(
    view: LpScalingView,
    cancellation: ExecutionControl,
    tolerance: Double,
    projected: DoubleArray,
    lower: DoubleArray,
    upper: DoubleArray,
    eligible: BooleanArray,
    seats: DoubleArray,
    status: Array<VarStatus>,
    locked: BooleanArray,
    headings: IntArray,
    selectedRows: IntArray,
    pivots: DoubleArray,
    selected: Int,
    charge: (Long) -> Boolean,
    addColumn: (DoubleArray, Double, Int) -> Unit,
): Boolean {
    val model = view.source
    val pointers = view.colPtr
    val rows = view.rowIdx
    val coefficients = view.colVal
    fun outside(row: Int, value: Double): Boolean =
        value < lower[row] - tolerance || value > upper[row] + tolerance
    fun outsideColumn(column: Int, value: Double): Boolean = !value.isFinite() ||
        (model.hasFiniteLower(column) && value < view.lowerD(column) - tolerance) ||
        (model.hasFiniteUpper(column) && value > view.upperD(column) + tolerance)

    if (!DualLeavingPricing.admitsIndex(model.m) || !charge(2L * model.m + selected)) return false
    val residual = IntArray(model.m)
    var violations = 0
    for (row in projected.indices) {
        if (!locked[row] && outside(row, projected[row])) residual[violations++] = row
    }
    if (DualLeavingPricing.admitsIndex(model.m, violations)) return false
    val direction = DoubleArray(model.m)
    val adjustments = DoubleArray(selected)
    val steps = LongHashSet()
    columns@ for (column in 0 until model.n) {
        if (cancellation() || !charge(1L)) return false
        if (!eligible[column] || status[column] == VarStatus.BASIC) continue
        val entries = pointers[column] until pointers[column + 1]
        if (!charge(entries.count().toLong())) return false
        if (entries.none { locked[rows[it]] }) continue
        if (!charge(3L * model.m + 3L * selected + entries.count())) return false
        direction.fill(0.0)
        for (entry in entries) direction[rows[entry]] = coefficients[entry]
        // Eliminate the new column through the selected lower triangular block.
        for (slot in 0 until selected) {
            val row = selectedRows[slot]
            val scale = direction[row] / pivots[slot]
            if (!scale.isFinite()) continue@columns
            adjustments[slot] = -scale
            if (scale == 0.0) continue
            val basic = headings[row]
            if (!charge(3L * (pointers[basic + 1] - pointers[basic]))) return false
            addColumn(direction, -scale, basic)
            if (!direction[row].isFinite() || abs(direction[row]) > tolerance) continue@columns
            direction[row] = 0.0
        }
        var maximum = 0.0
        for (value in direction) {
            if (!value.isFinite()) continue@columns
            maximum = maxOf(maximum, abs(value))
        }
        if (maximum == 0.0) continue
        steps.clear()
        moves@ for (index in 0 until violations) {
            if (!charge(4L)) return false
            val row = residual[index]
            val pivot = direction[row]
            if (abs(pivot) / maximum < MIN_CRASH_PIVOT_RATIO) continue
            val upperSide = projected[row] > upper[row] + tolerance
            val endpoint = if (upperSide) upper[row] else lower[row]
            val delta = (projected[row] - endpoint) / pivot
            if (outsideColumn(column, seats[column] + delta) || !steps.add(delta.toBits())) continue
            if (cancellation() || !charge(2L * model.m + 3L * selected)) return false
            for (slot in 0 until selected) {
                val basic = headings[selectedRows[slot]]
                if (outsideColumn(basic, seats[basic] + adjustments[slot] * delta)) continue@moves
            }
            var remaining = 0
            for (affected in projected.indices) {
                val next = projected[affected] - direction[affected] * delta
                if (!next.isFinite()) continue@moves
                if (!locked[affected] && outside(affected, next)) remaining++
            }
            if (!DualLeavingPricing.admitsIndex(model.m, remaining)) continue
            headings[row] = column
            status[column] = VarStatus.BASIC
            val logical = model.slackCol(row)
            status[logical] = when {
                model.fixed(logical) -> VarStatus.FIXED
                upperSide -> VarStatus.AT_UPPER
                else -> VarStatus.AT_LOWER
            }
            return true
        }
    }
    return false
}
