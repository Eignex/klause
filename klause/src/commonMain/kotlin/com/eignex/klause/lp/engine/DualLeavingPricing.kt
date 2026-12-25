package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import kotlin.math.abs

@Suppress("LongParameterList")
internal class DualLeavingPricing(
    private val basicVar: IntArray,
    private val gamma: DoubleArray,
    private val artificialBounds: SimplexArtificialBounds,
    private val observations: SimplexObservations,
    private val tolerance: Double,
    private val minIndexedRows: Int = LpEngineTuning.DEFAULT.minIndexedLeavingRows,
) {
    private val sparseLimit = indexCapacity(basicVar.size)
    private var collect = false
    private var storage: DualLeavingRows? = null
    private var active: DualLeavingRows? = null
    private var candidates: DualLeavingCandidates? = null
    private var selectedViolation = 0.0
    val violation: Double get() = abs(selectedViolation)
    val belowLower: Boolean get() = selectedViolation < 0.0

    fun begin(carryValues: Boolean = true) {
        collect = carryValues && admitsIndex(basicVar.size, minIndexedRows = minIndexedRows)
        active = null
        candidates?.clear()
    }

    @Suppress("ReturnCount")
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
        val retry = candidates
        if (!refresh && retry != null && retry.valid) {
            observations.dualLeavingRowsInspected += retry.selectBest()
            if (retry.size == 0) return -1
            selectedViolation = retry.selectedViolation
            return retry.selectedRow
        }
        return scan(numerical, beta, enforced, finiteLower, finiteUpper, collect)
    }

    fun update(
        spike: IndexedVector,
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
    ) {
        candidates?.clear()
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
        val index = active
        if (index != null) {
            val position = index.positionOf(row)
            val score = score(row, index.violationAt(position))
            observations.dualLeavingRowsInspected++
            if (score.isNaN()) active = null else index.setScore(position, score)
            return
        }
        val retry = candidates
        if (retry != null && retry.valid) {
            observations.dualLeavingRowsInspected += retry.updateScore(row, gamma[row])
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun scan(
        numerical: LpScalingView,
        beta: DoubleArray,
        enforced: BooleanArray?,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
        rebuild: Boolean,
    ): Int {
        var index = if (rebuild) storage?.also { it.clear() } else null
        var captureIndex = rebuild
        var retry: DualLeavingCandidates? = null
        var captureRetry = !rebuild
        candidates?.clear()
        var best = -1
        var bestScore = 0.0
        var bestPosition = -1
        var violatedCount = 0
        observations.dualLeavingRowsInspected += basicVar.size
        for (row in basicVar.indices) {
            val violation = violation(row, numerical, beta, enforced, finiteLower, finiteUpper)
            if (violation == 0.0) continue
            val score = score(row, violation)
            val position = violatedCount++
            if (best == -1 || score > bestScore) {
                best = row
                bestScore = score
                selectedViolation = violation
                bestPosition = position
            }
            if (captureIndex) {
                val target = index ?: DualLeavingRows(basicVar.size, sparseLimit).also {
                    storage = it
                    index = it
                }
                if (!target.append(row, violation, score)) {
                    captureIndex = false
                    if (!score.isNaN()) {
                        retry = prepareCandidates(target)
                        captureRetry = retry.append(row, violation, score)
                    }
                }
            } else if (captureRetry) {
                val target = retry ?: prepareCandidates(null).also { retry = it }
                captureRetry = target.append(row, violation, score)
            }
        }
        active = if (captureIndex) index else null
        if (!captureIndex && captureRetry && violatedCount > 0) {
            checkNotNull(retry).finishScan(bestPosition)
        } else {
            retry?.clear()
        }
        return best
    }

    private fun prepareCandidates(overflowed: DualLeavingRows?): DualLeavingCandidates {
        val target = candidates ?: DualLeavingCandidates(basicVar.size).also { candidates = it }
        target.clear()
        if (overflowed != null) target.copyFrom(overflowed)
        return target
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
        val below = if (finiteLower?.get(column) ?: artificialBounds.finiteLowerAt(model, column)) {
            artificialBounds.lowerAt(numerical, column) - value
        } else {
            Double.NEGATIVE_INFINITY
        }
        val above = if (finiteUpper?.get(column) ?: artificialBounds.finiteUpperAt(model, column)) {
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

    companion object {
        // A sparse violation set benefits from incremental scores; dense sets keep the full scan.
        fun admitsIndex(
            rows: Int,
            violations: Int = 0,
            minIndexedRows: Int = LpEngineTuning.DEFAULT.minIndexedLeavingRows,
        ): Boolean = rows >= minIndexedRows && violations <= indexCapacity(rows)

        private fun indexCapacity(rows: Int): Int = rows / 8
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

    fun copyInto(targetRows: IntArray, targetViolations: DoubleArray, targetScores: DoubleArray) {
        members.copyInto(targetRows, endIndex = size)
        violations.copyInto(targetViolations, endIndex = size)
        scores.copyInto(targetScores, endIndex = size)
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

// Packed violated rows retained within one iteration so Devex weight retries avoid rescanning all m rows.
// Heapifies lazily on the first retry so zero-retry iterations pay no heap cost.
private class DualLeavingCandidates(capacity: Int) {
    private val rows = IntArray(capacity)
    private val violations = DoubleArray(capacity)
    private val scores = DoubleArray(capacity)
    var size = 0
        private set
    private var selected = -1
    private var heapified = false
    var valid = false
        private set

    fun clear() {
        size = 0
        selected = -1
        heapified = false
        valid = false
    }

    fun copyFrom(source: DualLeavingRows) {
        size = source.size
        source.copyInto(rows, violations, scores)
        heapified = false
    }

    fun append(row: Int, violation: Double, score: Double): Boolean {
        if (score.isNaN()) {
            clear()
            return false
        }
        val at = size++
        rows[at] = row
        violations[at] = violation
        scores[at] = score
        return true
    }

    fun finishScan(bestPosition: Int) {
        valid = size > 0 && bestPosition in 0 until size
        heapified = false
        selected = if (valid) bestPosition else -1
    }

    val selectedRow: Int get() = rows[selected]
    val selectedViolation: Double get() = violations[selected]

    fun updateScore(row: Int, weight: Double): Int {
        val position = if (valid) positionOf(row) else -1
        val violation = if (position >= 0) violations[position] else Double.NaN
        val score = violation * violation / weight
        if (score.isNaN()) {
            clear()
            return 0
        }
        val previous = scores[position]
        scores[position] = score
        return when {
            !heapified -> 1
            score < previous -> siftDown(position)
            else -> siftUp(position)
        }
    }

    fun selectBest(): Int = when {
        size == 0 -> {
            selected = -1
            0
        }
        !heapified -> {
            for (position in (size ushr 1) - 1 downTo 0) siftDown(position)
            heapified = true
            selected = 0
            size
        }
        else -> {
            selected = 0
            1
        }
    }

    private fun positionOf(row: Int): Int {
        if (selected in 0 until size && rows[selected] == row) return selected
        for (i in 0 until size) {
            if (rows[i] == row) return i
        }
        return -1
    }

    private fun better(a: Int, b: Int): Boolean {
        val sa = scores[a]
        val sb = scores[b]
        return sa > sb || (sa == sb && rows[a] < rows[b])
    }

    private fun swap(a: Int, b: Int) {
        val row = rows[a]
        rows[a] = rows[b]
        rows[b] = row
        val violation = violations[a]
        violations[a] = violations[b]
        violations[b] = violation
        val score = scores[a]
        scores[a] = scores[b]
        scores[b] = score
    }

    private fun siftDown(start: Int): Int {
        var pos = start
        var inspected = 1
        while (true) {
            val left = (pos shl 1) + 1
            if (left >= size) break
            val right = left + 1
            var best = left
            inspected++
            if (right < size) {
                inspected++
                if (better(right, left)) best = right
            }
            if (!better(best, pos)) break
            swap(pos, best)
            pos = best
        }
        return inspected
    }

    private fun siftUp(start: Int): Int {
        var pos = start
        var inspected = 1
        while (pos > 0) {
            val parent = (pos - 1) ushr 1
            inspected++
            if (!better(pos, parent)) break
            swap(pos, parent)
            pos = parent
        }
        return inspected
    }
}
