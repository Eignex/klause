package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

@Suppress("LongParameterList")
internal class DualLeavingPricing(
    private val basicVar: IntArray,
    private val gamma: DoubleArray,
    private val artificialBounds: SimplexArtificialBounds,
    private val observations: SimplexObservations,
    private val tolerance: Double,
) {
    private val sparseLimit = basicVar.size / 8
    private var collect = false
    private var storage: DualLeavingRows? = null
    private var active: DualLeavingRows? = null
    private var scanStorage: IntArrayList? = null
    private var boundedScanRows: IntArrayList? = null
    private var selectedViolation = 0.0
    val violation: Double get() = abs(selectedViolation)
    val belowLower: Boolean get() = selectedViolation < 0.0

    fun begin(carryValues: Boolean, finiteLower: BooleanArray? = null, finiteUpper: BooleanArray? = null) {
        collect = carryValues && basicVar.size >= MIN_INDEXED_ROWS
        active = null
        boundedScanRows = if (collect && finiteLower != null && finiteUpper != null) {
            val rows = scanStorage ?: IntArrayList().also { scanStorage = it }
            rows.clear()
            for (row in basicVar.indices) {
                val column = basicVar[row]
                if (finiteLower[column] || finiteUpper[column]) rows.add(row)
            }
            // The open sides persist for the pass. A free basic cannot violate a bound and leave its row.
            rows.takeIf { it.size <= basicVar.size - sparseLimit }
        } else null
    }

    fun select(
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
        refresh: Boolean,
    ): Int {
        val index = active
        if (!refresh && index != null) {
            observations.dualLeavingIndexedSelections++
            observations.dualLeavingRowsInspected += index.size
            val best = index.best()
            if (best < 0) return -1
            selectedViolation = index.violationAt(best)
            return index.rowAt(best)
        }
        return scan(numerical, beta, enforced, finiteLower, finiteUpper, refresh && collect)
    }

    fun update(
        spike: IndexedVector,
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
    ) {
        val index = active ?: return
        if (spike.count > sparseLimit) {
            active = null
            return
        }
        // A carried pivot changes the basic values and Devex scores only on the spike's support.
        // This includes the pivot row, whose basic column and therefore bounds also change.
        spike.forEachStored { row, _ ->
            observations.dualLeavingRowsInspected++
            val violation = violation(row, numerical, beta, enforced, finiteLower, finiteUpper)
            val score = if (violation == 0.0) 0.0 else score(row, violation)
            if (!index.update(row, violation, score)) {
                active = null
                return
            }
        }
    }

    fun correctWeight(row: Int) {
        val index = active ?: return
        val position = index.positionOf(row)
        val score = score(row, index.violationAt(position))
        observations.dualLeavingRowsInspected++
        if (score.isNaN()) active = null else index.setScore(position, score)
    }

    private fun scan(
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
        rebuild: Boolean,
    ): Int {
        var index = if (rebuild) storage?.also { it.clear() } else null
        var capture = rebuild
        var best = -1
        var bestScore = 0.0
        val bounded = boundedScanRows
        val rows = bounded?.size ?: basicVar.size
        observations.dualLeavingRowsInspected += rows
        for (position in 0 until rows) {
            val row = bounded?.get(position) ?: position
            val violation = violation(row, numerical, beta, enforced, finiteLower, finiteUpper)
            if (violation == 0.0) continue
            val score = score(row, violation)
            if (best == -1 || score > bestScore) {
                best = row
                bestScore = score
                selectedViolation = violation
            }
            if (capture) {
                val target = index ?: DualLeavingRows(basicVar.size, sparseLimit).also {
                    storage = it
                    index = it
                }
                capture = target.append(row, violation, score)
            }
        }
        active = if (capture) index else null
        return best
    }

    private fun violation(
        row: Int,
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
    ): Double {
        val model = numerical.source
        val column = basicVar[row]
        if (enforced != null && column >= model.n && !enforced[column - model.n]) return 0.0
        val value = beta[row]
        val below = if (finiteLower?.get(column) ?: model.hasFiniteLower(column)) {
            artificialBounds.lowerAt(numerical, column) - value
        } else {
            Double.NEGATIVE_INFINITY
        }
        val above = if (finiteUpper?.get(column) ?: model.hasFiniteUpper(column)) {
            value - artificialBounds.upperAt(numerical, column)
        } else {
            Double.NEGATIVE_INFINITY
        }
        val isBelow = below >= above
        val violation = if (isBelow) below else above
        if (violation <= tolerance) return 0.0
        return if (isBelow) -violation else violation
    }

    private fun score(row: Int, violation: Double): Double = violation * violation / gamma[row]

    private companion object {
        const val MIN_INDEXED_ROWS = 64
    }
}

private class DualLeavingRows(rows: Int, capacity: Int) {
    private val positions = IntArray(rows)
    private val members = IntArray(capacity)
    private val violations = DoubleArray(capacity)
    private val scores = DoubleArray(capacity)
    var size = 0
        private set

    // A position from before clear is valid only if the current packed prefix maps it back.
    fun positionOf(row: Int): Int {
        val position = positions[row]
        return if (position < size && members[position] == row) position else -1
    }

    fun clear() {
        size = 0
    }

    fun append(row: Int, violation: Double, score: Double): Boolean {
        if (size == members.size || score.isNaN()) return false
        positions[row] = size
        members[size] = row
        violations[size] = violation
        scores[size++] = score
        return true
    }

    fun update(row: Int, violation: Double, score: Double): Boolean {
        val position = positionOf(row)
        if (position < 0) return violation == 0.0 || append(row, violation, score)
        if (violation == 0.0) {
            val last = --size
            if (position != last) {
                val moved = members[last]
                positions[moved] = position
                members[position] = moved
                violations[position] = violations[last]
                scores[position] = scores[last]
            }
            return true
        }
        if (score.isNaN()) return false
        violations[position] = violation
        scores[position] = score
        return true
    }

    fun rowAt(position: Int): Int = members[position]
    fun violationAt(position: Int): Double = violations[position]

    fun setScore(position: Int, score: Double) {
        scores[position] = score
    }

    fun best(): Int {
        if (size == 0) return -1
        var best = 0
        for (position in 1 until size) {
            val score = scores[position]
            val bestScore = scores[best]
            if (score > bestScore || (score == bestScore && members[position] < members[best])) best = position
        }
        return best
    }
}
