package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortByIntKey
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

internal class PreparedCrashOpening(
    val numerical: LpScalingView,
    private val rhs: DoubleArray,
    private val status: Array<VarStatus>,
    private val tolerance: Double,
) {
    private val model = numerical.source

    fun usesUpperSeat(row: Int): Boolean {
        val column = model.slackCol(row)
        val sign = model.exactCost(column).signum()
        return sign < 0 || (sign == 0 && !model.fixed(column) && model.hasFiniteUpper(column) &&
            (!model.hasFiniteLower(column) || rhs[row] > numerical.upperD(column) + tolerance))
    }

    fun projectsWithinBounds(column: Int, row: Int, value: Double): Boolean {
        val logical = model.slackCol(row)
        val target = when {
            model.fixed(logical) -> numerical.lowerD(logical)
            usesUpperSeat(row) -> numerical.upperD(logical)
            else -> numerical.lowerD(logical)
        }
        val seat = when (status[column]) {
            VarStatus.AT_LOWER, VarStatus.FIXED -> numerical.lowerD(column)
            VarStatus.AT_UPPER -> numerical.upperD(column)
            VarStatus.BASIC, VarStatus.FREE -> 0.0
        }
        val proposed = seat + (rhs[row] - target) / value
        return proposed.isFinite() &&
            (!model.hasFiniteLower(column) || proposed >= numerical.lowerD(column) - tolerance) &&
            (!model.hasFiniteUpper(column) || proposed <= numerical.upperD(column) + tolerance)
    }
}

// Triangular crash basis after Bixby, "Implementing the simplex method: the initial basis", ORSA J. Comput. 1992,
// https://doi.org/10.1287/ijoc.4.3.267. Only a proposal: [RevisedSimplex] factorizes it and checks reduced-cost signs.
// Basics are exact zero-cost columns, so the proposed duals are zero and each nonbasic side follows the exact cost
// sign; a missing required side declines the attempt instead of manufacturing a bound.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun triangularCrashBasis(
    model: LpModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
    workLimit: Long = 0L,
    violatedRows: BooleanArray? = null,
    opening: PreparedCrashOpening? = null,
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
        val rows = ArrayList<Int>()
        val values = ArrayList<Double>()
        fun append(row: Int, value: Double) {
            if (value != 0.0) {
                rows += row
                values += value
            }
        }
        if (opening == null) {
            model.forEachInColumnD(column, ::append)
        } else {
            val view = opening.numerical
            for (at in view.colPtr[column] until view.colPtr[column + 1]) append(view.rowIdx[at], view.colVal[at])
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
    val upperSeats = if (opening != null) BooleanArray(model.m) else null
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
                    if (opening != null) {
                        if (!charge(3)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
                        if (!opening.projectsWithinBounds(column, row, values[index])) continue
                    }
                    pivotRow = row
                    pivotMagnitude = magnitude
                }
            }
            if (pivotRow < 0 || !largestMagnitude.isFinite() ||
                pivotMagnitude / largestMagnitude < MIN_CRASH_PIVOT_RATIO
            ) continue
            // Later structural rows must have zero entries in this column. The other rows keep their logicals.
            for (row in rows) uncovered[row] = false
            headings[pivotRow] = column
            if (opening != null && opening.usesUpperSeat(pivotRow)) checkNotNull(upperSeats)[pivotRow] = true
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
            sign == 0 && column >= model.n && upperSeats?.get(column - model.n) == true -> VarStatus.AT_UPPER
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
