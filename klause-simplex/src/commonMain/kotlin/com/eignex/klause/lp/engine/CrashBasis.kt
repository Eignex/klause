package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

@InternalKlauseApi
enum class CrashBasisDecline {
    CANCELLED,
    RESOURCE_LIMIT,
    NO_STRUCTURAL_BASIS,
    NONZERO_BASIC_COST,
    INVALID_NONBASIC_SEAT,
}

@InternalKlauseApi
data class CrashBasisMetrics(
    val workOps: Long,
    val candidates: Int,
    val selected: Int,
    val passes: Int,
    val decline: CrashBasisDecline? = null,
)

@InternalKlauseApi
class CrashBasisAttempt(val basis: Basis?, val metrics: CrashBasisMetrics)

// Triangular crash basis after Bixby, "Implementing the simplex method: the initial basis", ORSA J. Comput. 1992,
// https://doi.org/10.1287/ijoc.4.3.267. Only a proposal: `RevisedSimplex` factorizes it and checks reduced-cost signs.
// Basics are zero-cost columns, so the proposed duals are zero and each nonbasic side follows its cost sign (exact
// in exact mode, binary64 in numerical mode); a missing side declines the attempt instead of manufacturing a bound.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
@InternalKlauseApi
fun triangularCrashBasis(
    model: LpModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
    workLimit: Long = 0L,
    violatedRows: BooleanArray? = null,
    minCrashPivotRatio: Double = LpEngineTuning.DEFAULT.minCrashPivotRatio,
    numericalMode: Boolean = false,
): CrashBasisAttempt {
    require(workLimit >= 0L)
    require(violatedRows == null || violatedRows.size == model.m)
    var work = 0L
    var candidates = 0
    var selectedCount = 0
    var passes = 0

    fun result(basis: Basis? = null, decline: CrashBasisDecline? = null) = CrashBasisAttempt(
        basis,
        CrashBasisMetrics(work, candidates, selectedCount, passes, decline),
    )

    fun charge(amount: Long): Boolean {
        work = if (Long.MAX_VALUE - work < amount) Long.MAX_VALUE else work + amount
        return workLimit == 0L || work <= workLimit
    }

    if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
    if (model.m == 0 || model.n == 0) return result(decline = CrashBasisDecline.NO_STRUCTURAL_BASIS)

    val supportRows = Array(model.n) { IntArray(0) }
    val supportValues = Array(model.n) { DoubleArray(0) }
    val eligible = BooleanArray(model.n)
    for (column in 0 until model.n) {
        if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
        val rows = IntArrayList()
        val values = ArrayList<Double>()
        model.forEachInColumnD(column) { row, value ->
            if (value != 0.0) {
                rows.add(row)
                values += value
            }
        }
        if (!charge(rows.size.toLong() + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        supportRows[column] = rows.toIntArray()
        supportValues[column] = values.toDoubleArray()
        eligible[column] = model.crashCostSignOrNull(column, numericalMode) == 0 && !rows.isEmpty()
        if (eligible[column]) candidates++
    }

    val uncovered = BooleanArray(model.m) { true }
    val selected = BooleanArray(model.n)
    val headings = IntArray(model.m) { model.slackCol(it) }
    if (violatedRows != null) {
        passes++
        val sortWork = model.n.toLong() * (1L + Int.SIZE_BITS - model.n.countLeadingZeroBits())
        if (workLimit > 0L && sortWork > workLimit - work) {
            return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        }
        charge(sortWork)
        val order = argsortByIntKey(model.n) { supportRows[it].size }
        for (column in order) {
            if (!eligible[column]) continue
            if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
            val rows = supportRows[column]
            val values = supportValues[column]
            if (!charge(2L * rows.size + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
            var pivotRow = -1
            var pivotMagnitude = 0.0
            var largestMagnitude = 0.0
            for (index in rows.indices) {
                val magnitude = abs(values[index])
                largestMagnitude = maxOf(largestMagnitude, magnitude)
                val row = rows[index]
                if (uncovered[row] && violatedRows[row] && magnitude > pivotMagnitude) {
                    pivotRow = row
                    pivotMagnitude = magnitude
                }
            }
            if (pivotRow < 0 || !largestMagnitude.isFinite() ||
                pivotMagnitude / largestMagnitude < minCrashPivotRatio
            ) continue
            // Later structural rows must have zero entries in this column. The other rows keep their logicals.
            for (row in rows) uncovered[row] = false
            headings[pivotRow] = column
            selectedCount++
        }
    }
    while (violatedRows == null) {
        passes++
        var bestColumn = -1
        var bestRow = -1
        var bestSupport = Int.MAX_VALUE
        var bestRatio = -1.0
        for (column in 0 until model.n) {
            if (!eligible[column] || selected[column]) continue
            if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
            val rows = supportRows[column]
            val values = supportValues[column]
            if (!charge(rows.size.toLong() + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
            var remaining = 0
            var pivotRow = -1
            var pivotMagnitude = 0.0
            var largestMagnitude = 0.0
            for (index in rows.indices) {
                val magnitude = abs(values[index])
                if (magnitude > largestMagnitude) largestMagnitude = magnitude
                if (uncovered[rows[index]]) {
                    remaining++
                    pivotRow = rows[index]
                    pivotMagnitude = magnitude
                }
            }
            if (remaining != 1 || largestMagnitude == 0.0 || !largestMagnitude.isFinite()) continue
            val ratio = pivotMagnitude / largestMagnitude
            if (!ratio.isFinite() || ratio < minCrashPivotRatio) continue
            val required = model.crashCostSignOrNull(model.slackCol(pivotRow), numericalMode) != 0
            val bestRequired = bestRow >= 0 && model.crashCostSignOrNull(model.slackCol(bestRow), numericalMode) != 0
            val better = when {
                bestColumn == -1 -> true
                required != bestRequired -> required
                rows.size != bestSupport -> rows.size < bestSupport
                ratio != bestRatio -> ratio > bestRatio
                else -> column < bestColumn
            }
            if (better) {
                bestColumn = column
                bestRow = pivotRow
                bestSupport = rows.size
                bestRatio = ratio
            }
        }
        if (bestColumn == -1) break
        selected[bestColumn] = true
        uncovered[bestRow] = false
        headings[bestRow] = bestColumn
        selectedCount++
    }
    if (selectedCount == 0) return result(decline = CrashBasisDecline.NO_STRUCTURAL_BASIS)
    if (headings.indices.any { model.crashCostSignOrNull(headings[it], numericalMode) != 0 }) {
        return result(decline = CrashBasisDecline.NONZERO_BASIC_COST)
    }

    val status = Array(model.numVars) { VarStatus.BASIC }
    val basic = BooleanArray(model.numVars)
    for (heading in headings) basic[heading] = true
    for (column in 0 until model.numVars) {
        if (basic[column]) continue
        if (!charge(1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        val sign = model.crashCostSignOrNull(column, numericalMode)
            ?: return result(decline = CrashBasisDecline.INVALID_NONBASIC_SEAT)
        status[column] = when {
            model.fixed(column) -> VarStatus.FIXED
            sign > 0 && model.hasFiniteLower(column) -> VarStatus.AT_LOWER
            sign < 0 && model.hasFiniteUpper(column) -> VarStatus.AT_UPPER
            sign == 0 && model.hasFiniteLower(column) -> VarStatus.AT_LOWER
            sign == 0 && model.hasFiniteUpper(column) -> VarStatus.AT_UPPER
            sign == 0 -> VarStatus.FREE
            else -> return result(decline = CrashBasisDecline.INVALID_NONBASIC_SEAT)
        }
    }
    for (heading in headings) status[heading] = VarStatus.BASIC
    val captureEligible = status.none { it == VarStatus.FIXED }
    return result(Basis(headings, status, captureEligible))
}

// A selected pivot row keeps its logical at the repaired endpoint. Later columns have zero in all
// selected pivot rows, so ordering the structural block by selection gives a lower triangular basis.
@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
@InternalKlauseApi
fun forwardFeasibilityCrashBasis(
    view: LpScalingView,
    initialSeats: Array<VarStatus>,
    initialRhs: DoubleArray,
    tolerance: Double,
    cancellation: ExecutionControl,
    workLimit: Long,
    minCrashPivotRatio: Double = LpEngineTuning.DEFAULT.minCrashPivotRatio,
    numericalMode: Boolean = view.numericalMode,
    addColumn: (DoubleArray, Double, Int) -> Unit,
): CrashBasisAttempt {
    require(workLimit > 0L && tolerance >= 0.0)
    val model = view.source
    require(initialRhs.size == model.m && initialSeats.size == model.numVars)
    var work = 0L
    var candidates = 0
    var selected = 0
    var limited = false

    fun result(basis: Basis? = null, decline: CrashBasisDecline? = null) = CrashBasisAttempt(
        basis, CrashBasisMetrics(work, candidates, selected, 1, decline),
    )

    fun charge(units: Long): Boolean {
        if (units > workLimit - work) {
            limited = true
            return false
        }
        work += units
        return true
    }

    if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
    if (model.m == 0 || model.n == 0) return result(decline = CrashBasisDecline.NO_STRUCTURAL_BASIS)
    val sortWork = model.n.toLong() * (1L + Int.SIZE_BITS - model.n.countLeadingZeroBits())
    if (!charge(sortWork + 3L * model.numVars + 4L * model.m)) {
        return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
    }
    if (initialRhs.any { !it.isFinite() }) return result(decline = CrashBasisDecline.NO_STRUCTURAL_BASIS)
    val headings = IntArray(model.m) { model.slackCol(it) }
    if (headings.any { initialSeats[it] != VarStatus.BASIC || model.crashCostSignOrNull(it, numericalMode) != 0 }) {
        return result(decline = CrashBasisDecline.NONZERO_BASIC_COST)
    }
    val lower = DoubleArray(model.m) { row ->
        val logical = model.slackCol(row)
        if (model.hasFiniteLower(logical)) view.lowerD(logical) else Double.NEGATIVE_INFINITY
    }
    val upper = DoubleArray(model.m) { row ->
        val logical = model.slackCol(row)
        if (model.hasFiniteUpper(logical)) view.upperD(logical) else Double.POSITIVE_INFINITY
    }
    val status = initialSeats.copyOf()
    val eligible = BooleanArray(model.n)
    val structuralSeat = DoubleArray(model.n)
    val columnPointers = view.colPtr
    for (column in 0 until model.n) {
        if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
        val sign = model.crashCostSignOrNull(column, numericalMode)
            ?: return result(decline = CrashBasisDecline.INVALID_NONBASIC_SEAT)
        val seat = initialSeats[column]
        if ((sign > 0 && seat != VarStatus.AT_LOWER && seat != VarStatus.FIXED) ||
            (sign < 0 && seat != VarStatus.AT_UPPER && seat != VarStatus.FIXED)
        ) {
            return result(decline = CrashBasisDecline.INVALID_NONBASIC_SEAT)
        }
        structuralSeat[column] = when (seat) {
            VarStatus.AT_LOWER -> view.lowerD(column).takeIf { model.hasFiniteLower(column) }
            VarStatus.AT_UPPER -> view.upperD(column).takeIf { model.hasFiniteUpper(column) }
            VarStatus.FIXED -> view.lowerD(column).takeIf { model.fixed(column) }
            VarStatus.FREE -> 0.0.takeIf { !model.hasFiniteLower(column) && !model.hasFiniteUpper(column) }
            VarStatus.BASIC -> null
        } ?: return result(decline = CrashBasisDecline.INVALID_NONBASIC_SEAT)
        eligible[column] = sign == 0 && seat != VarStatus.FIXED && columnPointers[column + 1] > columnPointers[column]
        if (eligible[column]) candidates++
    }

    val projected = initialRhs.copyOf()
    val locked = BooleanArray(model.m)
    val order = argsortByIntKey(model.n) { columnPointers[it + 1] - columnPointers[it] }
    val rows = view.rowIdx
    val values = view.colVal
    fun violated(row: Int, value: Double): Boolean =
        value < lower[row] - tolerance || value > upper[row] + tolerance

    columns@ for (column in order) {
        if (!eligible[column]) continue
        if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
        val start = columnPointers[column]
        val end = columnPointers[column + 1]
        val degree = end - start
        if (!charge(2L * degree + 1L)) break
        var largest = 0.0
        var originalViolations = 0
        for (entry in start until end) {
            val row = rows[entry]
            if (locked[row]) continue@columns
            largest = maxOf(largest, abs(values[entry]))
            if (violated(row, projected[row])) originalViolations++
        }
        if (originalViolations == 0 || largest == 0.0 || !largest.isFinite()) continue
        val columnLower = if (model.hasFiniteLower(column)) view.lowerD(column) else Double.NEGATIVE_INFINITY
        val columnUpper = if (model.hasFiniteUpper(column)) view.upperD(column) else Double.POSITIVE_INFINITY
        var bestRow = -1
        var bestGain = 0
        var bestMagnitude = 0.0
        var bestDelta = 0.0
        var bestUpper = false
        moves@ for (entry in start until end) {
            val row = rows[entry]
            val current = projected[row]
            if (!violated(row, current)) continue
            val value = values[entry]
            val magnitude = abs(value)
            if (magnitude / largest < minCrashPivotRatio) continue
            val upperSide = current > upper[row] + tolerance
            val endpoint = if (upperSide) upper[row] else lower[row]
            val delta = (current - endpoint) / value
            val basic = structuralSeat[column] + delta
            if (!basic.isFinite() || basic < columnLower - tolerance || basic > columnUpper + tolerance) continue
            if (!charge(2L * degree + 1L)) break@columns
            var gain = originalViolations
            for (affected in start until end) {
                val affectedRow = rows[affected]
                val next = projected[affectedRow] - values[affected] * delta
                if (!next.isFinite()) continue@moves
                if (violated(affectedRow, next)) gain--
            }
            if (gain > bestGain || (gain > 0 && gain == bestGain && magnitude > bestMagnitude)) {
                bestRow = row
                bestGain = gain
                bestMagnitude = magnitude
                bestDelta = delta
                bestUpper = upperSide
            }
        }
        if (bestRow < 0) continue
        if (!charge(3L * degree + 1L)) break
        addColumn(projected, -bestDelta, column)
        for (entry in start until end) {
            if (!projected[rows[entry]].isFinite()) return result(decline = CrashBasisDecline.NO_STRUCTURAL_BASIS)
        }
        locked[bestRow] = true
        headings[bestRow] = column
        status[column] = VarStatus.BASIC
        val logical = model.slackCol(bestRow)
        status[logical] = when {
            model.fixed(logical) -> VarStatus.FIXED
            bestUpper -> VarStatus.AT_UPPER
            else -> VarStatus.AT_LOWER
        }
        selected++
    }
    if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
    if (selected == 0) {
        val decline = if (limited) CrashBasisDecline.RESOURCE_LIMIT else CrashBasisDecline.NO_STRUCTURAL_BASIS
        return result(decline = decline)
    }
    return result(Basis(headings, status, status.none { it == VarStatus.FIXED }))
}

private fun LpModel.crashCostSignOrNull(column: Int, numericalMode: Boolean): Int? = if (numericalMode) {
    val cost = costD(column)
    when {
        !cost.isFinite() -> null
        cost > 0.0 -> 1
        cost < 0.0 -> -1
        else -> 0
    }
} else {
    exactCost(column).signum()
}
