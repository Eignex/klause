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

private class CrashColumnSupport(capacity: Int) {
    val rows = IntArray(capacity)
    val magnitudes = DoubleArray(capacity)
    var size = 0
        private set

    fun add(row: Int, magnitude: Double) {
        rows[size] = row
        magnitudes[size] = magnitude
        size++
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

    val pointers = model.doubleView?.colPtr ?: model.csc.colPtr
    val supports = ArrayList<CrashColumnSupport>(model.n)
    val eligible = BooleanArray(model.n)
    for (column in 0 until model.n) {
        if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
        val support = CrashColumnSupport(pointers[column + 1] - pointers[column])
        model.forEachInColumnD(column) { row, value ->
            if (value != 0.0) support.add(row, abs(value))
        }
        if (!charge(support.size.toLong() + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
        supports += support
        eligible[column] = model.exactCost(column).isZero && support.size > 0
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
        val order = argsortByIntKey(model.n) { supports[it].size }
        for (column in order) {
            if (!eligible[column]) continue
            if (cancellation()) return result(decline = CrashBasisDecline.CANCELLED)
            val support = supports[column]
            if (!charge(2L * support.size + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
            var pivotRow = -1
            var pivotMagnitude = 0.0
            var largestMagnitude = 0.0
            for (index in 0 until support.size) {
                val magnitude = support.magnitudes[index]
                largestMagnitude = maxOf(largestMagnitude, magnitude)
                val row = support.rows[index]
                if (uncovered[row] && violatedRows[row] && magnitude > pivotMagnitude) {
                    pivotRow = row
                    pivotMagnitude = magnitude
                }
            }
            if (pivotRow < 0 || !largestMagnitude.isFinite() ||
                pivotMagnitude / largestMagnitude < MIN_CRASH_PIVOT_RATIO
            ) continue
            // Later structural rows must have zero entries in this column. The other rows keep their logicals.
            for (index in 0 until support.size) uncovered[support.rows[index]] = false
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
            val support = supports[column]
            if (!charge(support.size.toLong() + 1L)) return result(decline = CrashBasisDecline.RESOURCE_LIMIT)
            var remaining = 0
            var pivotRow = -1
            var pivotMagnitude = 0.0
            var largestMagnitude = 0.0
            for (index in 0 until support.size) {
                val magnitude = support.magnitudes[index]
                if (magnitude > largestMagnitude) largestMagnitude = magnitude
                if (uncovered[support.rows[index]]) {
                    remaining++
                    pivotRow = support.rows[index]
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
                support.size != bestSupport -> support.size < bestSupport
                ratio != bestRatio -> ratio > bestRatio
                else -> column < bestColumn
            }
            if (better) {
                bestColumn = column
                bestRow = pivotRow
                bestSupport = support.size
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
