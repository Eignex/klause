package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
internal fun observeForwardOpening(
    view: LpScalingView,
    cancellation: ExecutionControl,
    tolerance: Double,
    initial: DoubleArray,
    projected: DoubleArray,
    lower: DoubleArray,
    upper: DoubleArray,
    eligible: BooleanArray,
    visited: BooleanArray,
    seats: DoubleArray,
    status: Array<VarStatus>,
    locked: BooleanArray,
    headings: IntArray,
    selectedRows: IntArray,
    pivots: DoubleArray,
    selected: Int,
    ordinaryWork: Long,
    ordinaryLimit: Long,
    ordinaryLimited: Boolean,
    addColumn: (DoubleArray, Double, Int) -> Unit,
) {
    val model = view.source
    val pointers = view.colPtr
    val rows = view.rowIdx
    val values = view.colVal
    fun outside(row: Int, value: Double): Boolean =
        value < lower[row] - tolerance || value > upper[row] + tolerance
    fun outsideColumn(column: Int, value: Double): Boolean = !value.isFinite() ||
        (model.hasFiniteLower(column) && value < view.lowerD(column) - tolerance) ||
        (model.hasFiniteUpper(column) && value > view.upperD(column) + tolerance)

    val residual = BooleanArray(model.m) { !locked[it] && outside(it, projected[it]) }
    val residualCount = residual.count { it }
    val lockedCover = BooleanArray(model.m)
    val availableCover = BooleanArray(model.m)
    val unvisitedCover = BooleanArray(model.m)
    val usesLocked = BooleanArray(model.n)
    var lockedCandidates = 0
    var unlockedCandidates = 0
    var unvisitedCandidates = 0
    for (column in 0 until model.n) {
        if (!eligible[column] || status[column] == VarStatus.BASIC) continue
        val entries = pointers[column] until pointers[column + 1]
        usesLocked[column] = entries.any { locked[rows[it]] }
        if (entries.none { residual[rows[it]] }) continue
        val coverage = if (usesLocked[column]) lockedCover else availableCover
        for (entry in entries) {
            val row = rows[entry]
            if (!residual[row]) continue
            coverage[row] = true
            if (!visited[column]) unvisitedCover[row] = true
        }
        if (!visited[column]) unvisitedCandidates++
        if (usesLocked[column]) lockedCandidates++ else unlockedCandidates++
    }

    val direction = DoubleArray(model.m)
    val adjustments = DoubleArray(selected)
    var probeWork = 0L
    var probeLimited = false
    var blockedBest = 0
    var availableBest = 0
    var bestColumn = -1
    var coupledWins = 0
    var blockedBounds = 0
    var boundaryMoves = 0
    fun charge(units: Long): Boolean {
        if (units > 8_000_000L - probeWork || cancellation()) {
            probeLimited = true
            return false
        }
        probeWork += units
        return true
    }
    columns@ for (column in 0 until model.n) {
        if (!eligible[column] || status[column] == VarStatus.BASIC) continue
        if (!charge(3L * model.m + selected)) break
        direction.fill(0.0)
        for (entry in pointers[column] until pointers[column + 1]) direction[rows[entry]] = values[entry]
        for (slot in 0 until selected) {
            val row = selectedRows[slot]
            val scale = direction[row] / pivots[slot]
            if (!scale.isFinite()) continue@columns
            adjustments[slot] = -scale
            if (scale == 0.0) continue
            val basic = headings[row]
            if (!charge(3L * (pointers[basic + 1] - pointers[basic]))) break@columns
            addColumn(direction, -scale, basic)
        }
        for (slot in 0 until selected) {
            val row = selectedRows[slot]
            if (!direction[row].isFinite() || abs(direction[row]) > tolerance) continue@columns
            direction[row] = 0.0
        }
        var maximum = 0.0
        for (value in direction) {
            if (!value.isFinite()) continue@columns
            maximum = maxOf(maximum, abs(value))
        }
        if (maximum == 0.0) continue
        var best = 0
        moves@ for (row in residual.indices) {
            if (!residual[row] || abs(direction[row]) / maximum < 1e-7) continue
            val endpoint = if (projected[row] > upper[row] + tolerance) upper[row] else lower[row]
            val delta = (projected[row] - endpoint) / direction[row]
            if (outsideColumn(column, seats[column] + delta)) continue
            if (!charge(2L * model.m + 3L * selected)) break@columns
            boundaryMoves++
            var gain = residualCount
            for (affected in direction.indices) {
                val next = projected[affected] - direction[affected] * delta
                if (!next.isFinite()) continue@moves
                if (!locked[affected] && outside(affected, next)) gain--
            }
            if (gain <= 0) continue
            for (slot in 0 until selected) {
                val basic = headings[selectedRows[slot]]
                if (outsideColumn(basic, seats[basic] + adjustments[slot] * delta)) {
                    blockedBounds++
                    continue@moves
                }
            }
            best = maxOf(best, gain)
        }
        if (usesLocked[column]) {
            if (best > blockedBest) bestColumn = column
            blockedBest = maxOf(blockedBest, best)
            if (best > 0) coupledWins++
        } else {
            availableBest = maxOf(availableBest, best)
        }
    }

    val onlyLocked = residual.indices.count { lockedCover[it] && !availableCover[it] }
    val noSupport = residual.indices.count { residual[it] && !lockedCover[it] && !availableCover[it] }
    val remaining = residualCount - onlyLocked - noSupport
    val initialCount = initial.indices.count { outside(it, initial[it]) }
    println(
        "LPCRASH_SCREEN|rows=${model.m}|initial=$initialCount|selected=$selected|residual=$residualCount" +
            "|onlyLocked=$onlyLocked|unlockedSupport=$remaining|noSupport=$noSupport" +
            "|lockedCandidates=$lockedCandidates|unlockedCandidates=$unlockedCandidates" +
            "|unvisitedCandidates=$unvisitedCandidates|unvisitedRows=${unvisitedCover.count { it }}" +
            "|ordinaryWork=$ordinaryWork|ordinaryLimit=$ordinaryLimit|ordinaryLimited=$ordinaryLimited" +
            "|coupledBest=$blockedBest|coupledWins=$coupledWins|bestColumn=$bestColumn|unlockedBest=$availableBest" +
            "|blockedBounds=$blockedBounds|boundaryMoves=$boundaryMoves|probeWork=$probeWork|probeLimited=$probeLimited",
    )
}
