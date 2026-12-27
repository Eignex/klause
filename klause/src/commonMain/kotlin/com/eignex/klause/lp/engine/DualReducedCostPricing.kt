package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.GenerationMarks
import kotlin.math.abs

@Suppress("LongParameterList")
internal class DualReducedCostPricing(
    basis: SimplexBasisLifecycle,
    private val workspace: SimplexWorkspace,
    private val costPerturbation: SimplexCostPerturbation,
    private val operations: DualBasisOperations,
    private val observations: SimplexObservations,
    private val work: LpWork,
    private val tolerance: Double,
) {
    private val status = basis.status
    private val columns by lazy(LazyThreadSafetyMode.NONE) {
        work.add(2L * status.size)
        Columns(status.size)
    }
    private var active: Columns? = null
    private var duals: DoubleArray? = null
    private var updates = 0
    private var accumulatedDrift = 0.0
    val carried: Boolean get() = updates > 0

    fun clear() {
        duals = null
        active = null
        updates = 0
        accumulatedDrift = 0.0
    }

    fun prepare(carry: Boolean) {
        if (duals != null) return
        duals = operations.objectiveDuals()
        if (carry) active = columns.also { it.refresh() }
    }

    fun price(numerical: LpScalingView, column: Int): Double {
        val cache = active
        if (cache != null && cache.contains(column)) return cache.values[column]
        val reduced = costPerturbation.costAt(numerical, column) - operations.dotColumn(checkNotNull(duals), column)
        observations.dualEnteringColumnEntries += operations.columnNnz(column)
        cache?.set(column, reduced)
        return reduced
    }

    // y' = y + step * rho, with step = d(entering) / (rho * A(entering)). Keep the same
    // update on known reduced costs. A column first priced after this pivot can use y' directly.
    // A negative `touched` signals a dense `pivotRowEntries` array spanning all `status.size` columns.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    fun advance(
        row: IndexedVector,
        rowNorm: Double,
        epoch: Int,
        touched: Int,
        entering: Int,
        leaving: Int,
        spikePivot: Double,
    ) {
        val cache = active ?: return clear()
        val entries = workspace.pivotRowEntries
        val alpha = entries[entering]
        val step = cache.values[entering] / alpha
        val pivotError = abs(alpha - spikePivot)
        val driftAllowance = carriedStateDriftAllowance(tolerance)
        val remainingDrift = driftAllowance - accumulatedDrift
        val stepScale = maxOf(1.0, abs(step))
        val leavingResidual = abs(entries[leaving] - 1.0)
        val baseDrift = (abs(step) * pivotError) / stepScale + leavingResidual +
            abs(step) * rowNorm * ROUNDING_MARGIN
        if (!step.isFinite() || !spikePivot.isFinite() ||
            pivotError > abs(alpha) * pivotRelativeError(tolerance) ||
            (touched >= 0 && workspace.columnEpochs[leaving] != epoch) ||
            !baseDrift.isFinite() || baseDrift > remainingDrift
        ) return clear()

        if (step == 0.0) {
            // Dual-degenerate pivot: y' = y and every nonbasic reduced cost is unchanged.
            work.add(1L)
            cache.set(leaving, 0.0)
            cache.set(entering, 0.0)
            accumulatedDrift += baseDrift
            updates++
            return
        }

        val dense = touched < 0
        val columnCount = if (dense) status.size else touched
        work.add(columnCount.toLong() + 2L * row.count)
        var maxBasicLeak = 0.0
        var maxColumnDrift = 0.0
        val cacheValues = cache.values
        if (dense) {
            for (column in status.indices) {
                if (column == leaving || column == entering) continue
                val entry = entries[column]
                if (entry == 0.0) continue
                val change = step * entry
                if (!change.isFinite()) return clear()
                if (status[column] == VarStatus.BASIC) {
                    val absChange = abs(change)
                    if (absChange > maxBasicLeak * stepScale) {
                        maxBasicLeak = absChange / stepScale
                        if (baseDrift + maxBasicLeak + maxColumnDrift > remainingDrift) return clear()
                    }
                } else if (cache.contains(column)) {
                    val value = cacheValues[column]
                    val reduced = value - change
                    if (!reduced.isFinite()) return clear()
                    if (change != 0.0) {
                        val scale = maxOf(1.0, abs(reduced))
                        val numer = maxOf(abs(value), abs(change)) * ROUNDING_MARGIN
                        if (numer > maxColumnDrift * scale) {
                            maxColumnDrift = numer / scale
                            if (baseDrift + maxBasicLeak + maxColumnDrift > remainingDrift) return clear()
                        }
                    }
                    cacheValues[column] = reduced
                }
            }
        } else {
            val touchedCols = workspace.touchedColumns
            for (i in 0 until touched) {
                val column = touchedCols[i]
                if (column == leaving || column == entering) continue
                val change = step * entries[column]
                if (!change.isFinite()) return clear()
                if (status[column] == VarStatus.BASIC) {
                    val absChange = abs(change)
                    if (absChange > maxBasicLeak * stepScale) {
                        maxBasicLeak = absChange / stepScale
                        if (baseDrift + maxBasicLeak + maxColumnDrift > remainingDrift) return clear()
                    }
                } else if (cache.contains(column)) {
                    val value = cacheValues[column]
                    val reduced = value - change
                    if (!reduced.isFinite()) return clear()
                    if (change != 0.0) {
                        val scale = maxOf(1.0, abs(reduced))
                        val numer = maxOf(abs(value), abs(change)) * ROUNDING_MARGIN
                        if (numer > maxColumnDrift * scale) {
                            maxColumnDrift = numer / scale
                            if (baseDrift + maxBasicLeak + maxColumnDrift > remainingDrift) return clear()
                        }
                    }
                    cacheValues[column] = reduced
                }
            }
        }
        val y = checkNotNull(duals)
        // The paused proposal can read this shared vector even if one of the later row updates is rejected.
        val next = workspace.boundChange
        var maxDualDrift = 0.0
        row.forEachStored { i, rho ->
            val change = step * rho
            val value = y[i] + change
            if (!value.isFinite()) return clear()
            if (change != 0.0) {
                val scale = maxOf(1.0, abs(value))
                val numer = maxOf(abs(y[i]), abs(change)) * ROUNDING_MARGIN
                if (numer > maxDualDrift * scale) {
                    maxDualDrift = numer / scale
                    if (baseDrift + maxBasicLeak + maxOf(maxColumnDrift, maxDualDrift) > remainingDrift) {
                        return clear()
                    }
                }
            }
            next[i] = value
        }
        row.forEachStored { i, _ -> y[i] = next[i] }
        cache.set(leaving, -step)
        cache.set(entering, 0.0)
        accumulatedDrift += baseDrift + maxBasicLeak + maxOf(maxColumnDrift, maxDualDrift)
        updates++
    }

    private class Columns(size: Int) {
        val values = DoubleArray(size)
        private val fresh = GenerationMarks(size)

        fun refresh() = fresh.clear()

        fun contains(column: Int): Boolean = column in fresh

        fun set(column: Int, value: Double) {
            fresh.add(column)
            values[column] = value
        }
    }
}
