package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import kotlin.math.abs

internal enum class CrashBasisDecline {
    CANCELLED,
    RESOURCE_LIMIT,
    NO_STRUCTURAL_BASIS,
    NONZERO_BASIC_COST,
    INVALID_NONBASIC_SEAT,
}

internal data class CrashBasisMetrics(
    val workOps: Long,
    val candidates: Int,
    val selected: Int,
    val passes: Int,
    val decline: CrashBasisDecline? = null,
)

internal class CrashBasisAttempt(val basis: Basis?, val metrics: CrashBasisMetrics)

// Triangular crash basis after Bixby, "Implementing the simplex method: the initial basis", ORSA J. Comput. 1992,
// https://doi.org/10.1287/ijoc.4.3.267. Only a proposal: [RevisedSimplex] factorizes it and checks reduced-cost signs.
// Basics are exact zero-cost columns, so the proposed duals are zero and each nonbasic side follows the exact cost
// sign; a missing required side declines the attempt instead of manufacturing a bound.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun triangularCrashBasis(
    model: LpModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
    workLimit: Long = 0L,
): CrashBasisAttempt {
    require(workLimit >= 0L)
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
        val rows = ArrayList<Int>()
        val values = ArrayList<Double>()
        model.forEachInColumnD(column) { row, value ->
            if (value != 0.0) {
                rows += row
                values += value
            }
        }
        if (!charge(rows.size.toLong() + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        supportRows[column] = rows.toIntArray()
        supportValues[column] = values.toDoubleArray()
        eligible[column] = model.exactCost(column).isZero && rows.isNotEmpty()
        if (eligible[column]) candidates++
    }

    val uncovered = BooleanArray(model.m) { true }
    val selected = BooleanArray(model.n)
    val headings = IntArray(model.m) { model.slackCol(it) }
    while (true) {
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
            if (!ratio.isFinite() || ratio < MIN_CRASH_PIVOT_RATIO) continue
            val required = !model.exactCost(model.slackCol(pivotRow)).isZero
            val bestRequired = bestRow >= 0 && !model.exactCost(model.slackCol(bestRow)).isZero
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
    if (headings.indices.any { !model.exactCost(headings[it]).isZero }) {
        return result(decline = CrashBasisDecline.NONZERO_BASIC_COST)
    }

    val status = Array(model.numVars) { VarStatus.BASIC }
    val basic = BooleanArray(model.numVars)
    for (heading in headings) basic[heading] = true
    for (column in 0 until model.numVars) {
        if (basic[column]) continue
        if (!charge(1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        val sign = model.exactCost(column).signum()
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

private const val MIN_CRASH_PIVOT_RATIO = 1e-7

internal fun violatedRowCrashBasis(model: LpModel, funding: LpProjectionMeter): Basis? {
    val exact = model.exactState?.model ?: return null
    val matrix = model.doubleView ?: return null
    if (model.n == 0 || model.m == 0) return null
    val orderWork = maxOf(1, Int.SIZE_BITS - model.m.countLeadingZeroBits()) * model.m.toLong()
    funding.reserve(5L * model.numVars + orderWork * 3L + matrix.colVal.size,
        32L * model.numVars + 8L * model.m + 512L, matrix = true)
    val slacks = DoubleArray(model.m, model::rhsD)
    val movable = BooleanArray(model.n)
    val magnitudes = DoubleArray(model.n)
    val values = DoubleArray(model.n)
    val headings = IntArray(model.m, model::slackCol)
    val statuses = Array(model.numVars) { VarStatus.BASIC }
    for (column in 0 until model.n) {
        funding.poll()
        val bounds = exact.column(column).bounds
        val cost = model.exactCost(column).signum()
        val seat = when {
            bounds.fixed -> VarStatus.FIXED
            cost > 0 && bounds.lower != null -> VarStatus.AT_LOWER
            cost < 0 && bounds.upper != null -> VarStatus.AT_UPPER
            cost == 0 && bounds.lower != null -> VarStatus.AT_LOWER
            cost == 0 && bounds.upper != null -> VarStatus.AT_UPPER
            cost == 0 -> VarStatus.FREE
            else -> return null
        }
        val start = when (seat) {
            VarStatus.AT_LOWER, VarStatus.FIXED -> requireNotNull(bounds.lower).number.approximation
            VarStatus.AT_UPPER -> requireNotNull(bounds.upper).number.approximation
            VarStatus.FREE, VarStatus.BASIC -> 0.0
        }
        values[column] = start
        statuses[column] = seat
        movable[column] = cost == 0 && !bounds.fixed
        model.forEachInColumnD(column) { row, value ->
            magnitudes[column] = maxOf(magnitudes[column], abs(value))
            slacks[row] -= value * start
        }
    }
    val violations = DoubleArray(model.m) { row ->
        val target = crashSlackTarget(model, row, slacks[row])
        if (target.isFinite()) abs(target - slacks[row]) else 0.0
    }
    if (violations.all { it == 0.0 }) return null
    val rows = model.rowIndex(funding)
    val order = argsortBy(model.m) { a, b -> violations[b].compareTo(violations[a]) }
    var selected = 0
    for (row in order) {
        funding.poll()
        val target = crashSlackTarget(model, row, slacks[row])
        if (!target.isFinite()) continue
        val range = rows.rowPtr[row] until rows.rowPtr[row + 1]
        funding.reserve(2L * range.count() + 1L, 0L, matrix = true)
        var best = -1
        var bestDegree = Int.MAX_VALUE
        var bestRatio = 0.0
        var bestDelta = 0.0
        for (position in range) {
            val column = rows.colIdx[position]
            if (!movable[column]) continue
            val start = matrix.colPtr[column]
            val end = matrix.colPtr[column + 1]
            val degree = end - start
            funding.reserve(Int.SIZE_BITS - degree.countLeadingZeroBits() + 1L, 0L, matrix = true)
            val pivot = matrix.rowIdx.binarySearch(row, start, end)
            if (pivot < 0) continue
            val coefficient = matrix.colVal[pivot]
            val ratio = abs(coefficient) / magnitudes[column]
            if (!ratio.isFinite() || ratio < MIN_CRASH_PIVOT_RATIO) continue
            val delta = (slacks[row] - target) / coefficient
            val value = values[column] + delta
            val bounds = exact.column(column).bounds
            if (!value.isFinite() || value < (bounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY) ||
                value > (bounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY)
            ) continue
            if (degree < bestDegree || (degree == bestDegree && ratio > bestRatio)) {
                best = column
                bestDegree = degree
                bestRatio = ratio
                bestDelta = delta
            }
        }
        if (best < 0) continue
        val slack = model.slackCol(row)
        if (!model.exactCost(slack).isZero) continue
        // Later selected columns are absent from this row, including exact entries lost during projection.
        for (position in range) movable[rows.colIdx[position]] = false
        headings[row] = best
        statuses[best] = VarStatus.BASIC
        statuses[slack] = when {
            model.fixed(slack) -> VarStatus.FIXED
            slacks[row] < target -> VarStatus.AT_LOWER
            else -> VarStatus.AT_UPPER
        }
        funding.reserve(bestDegree.toLong(), 0L, matrix = true)
        model.forEachInColumnD(best) { i, coefficient -> slacks[i] -= coefficient * bestDelta }
        selected++
    }
    if (selected == 0 || headings.any { !model.exactCost(it).isZero }) return null
    return Basis(headings, statuses, captureEligible = false)
}

private fun crashSlackTarget(model: LpModel, row: Int, value: Double): Double {
    if (!value.isFinite()) return Double.NaN
    val bounds = requireNotNull(model.exactState).model.column(model.slackCol(row)).bounds
    val lower = bounds.lower?.number?.approximation
    val upper = bounds.upper?.number?.approximation
    return when {
        lower != null && value < lower -> lower
        upper != null && value > upper -> upper
        else -> Double.NaN
    }
}
