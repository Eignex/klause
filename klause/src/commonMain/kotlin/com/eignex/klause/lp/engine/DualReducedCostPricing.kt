package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import kotlin.math.abs

internal class DualReducedCostPricing(
    basis: SimplexBasisLifecycle,
    private val workspace: SimplexWorkspace,
    private val operations: DualBasisOperations,
    private val observations: SimplexObservations,
    private val work: LpWork,
    private val tolerance: Double,
) {
    private val status = basis.status
    private val columnStorage = lazy(LazyThreadSafetyMode.NONE) {
        val storage = 2L * status.size
        observations.dualPriceStorageRequested = storage
        work.add(storage)
        observations.dualPriceStoragePaid = storage
        observations.dualPriceStoragePivot = observations.pivots
        Columns(status.size)
    }
    private val columns by columnStorage
    private var active: Columns? = null
    private var duals: DoubleArray? = null
    private var borrowedDuals = false
    private var deferredColumns = false
    private var updates = 0
    val carried: Boolean get() = updates > 0

    fun checkpointDuals(): DoubleArray? = duals

    fun clear() {
        duals = null
        active = null
        borrowedDuals = false
        deferredColumns = false
        updates = 0
    }

    fun prepare(carry: Boolean) {
        if (duals == null) {
            val prices = operations.objectiveDuals()
            duals = prices
            borrowedDuals = operations.importedEnteringPrices && prices !== workspace.dualValues
            deferredColumns = carry && borrowedDuals
            if (carry && !deferredColumns) activateColumns()
        } else if (deferredColumns && updates > 0) {
            val storage = 2L * status.size
            if (columnStorage.isInitialized() || work.canAdd(storage)) {
                activateColumns()
                deferredColumns = false
            } else {
                observations.dualPriceStorageRequested = storage
            }
        }
    }

    private fun activateColumns() {
        active = columns.also { it.refresh() }
    }

    fun price(numerical: LpScalingView, column: Int): Double {
        val cache = active
        if (cache != null && cache.contains(column)) return cache.values[column]
        val reduced = currentPrice(numerical, column)
        cache?.set(column, reduced)
        return reduced
    }

    private fun currentPrice(numerical: LpScalingView, column: Int): Double {
        val reduced = numerical.costD(column) - operations.dotColumn(checkNotNull(duals), column)
        observations.dualEnteringColumnEntries += operations.columnNnz(column)
        return reduced
    }

    // y' = y + step * rho, with step = d(entering) / (rho * A(entering)). Keep the same
    // update on known reduced costs. A column first priced after this pivot can use y' directly.
    @Suppress("LongParameterList", "ReturnCount")
    fun advance(
        row: IndexedVector,
        rowNorm: Double,
        epoch: Int,
        touched: Int,
        entering: Int,
        leaving: Int,
        spikePivot: Double,
        numerical: LpScalingView,
    ) {
        val cache = active
        if (cache == null && !deferredColumns) return clear()
        if (updates == REFRESH_INTERVAL - 1) return clear()
        val entries = workspace.pivotRowEntries
        val alpha = entries[entering]
        // The first imported price pass has one read per column. Retain the updated dual vector after
        // its pivot and seed individual reduced costs from it when the carried cache is needed.
        val enteringPrice = cache?.values?.get(entering) ?: currentPrice(numerical, entering)
        val step = enteringPrice / alpha
        val pivotError = abs(alpha - spikePivot)
        val driftAllowance = 0.25 * tolerance
        if (!step.isFinite() || !spikePivot.isFinite() ||
            pivotError > abs(alpha) * PIVOT_RELATIVE_ERROR || abs(step) * pivotError > driftAllowance ||
            workspace.columnEpochs[leaving] != epoch ||
            !(abs(entries[leaving] - 1.0) <= driftAllowance / maxOf(1.0, abs(step))) ||
            !((abs(step) * rowNorm) <= driftAllowance / ROUNDING_MARGIN)
        ) return clear()

        work.add(touched.toLong() + 2L * row.count)
        for (i in 0 until touched) {
            val column = workspace.touchedColumns[i]
            if (column == leaving || column == entering) continue
            val change = step * entries[column]
            if (!change.isFinite()) return clear()
            if (status[column] == VarStatus.BASIC) {
                if (abs(change) > driftAllowance) return clear()
            } else if (cache != null && cache.contains(column)) {
                val value = cache.values[column]
                val reduced = value - change
                if (!reduced.isFinite() || maxOf(abs(value), abs(change)) * ROUNDING_MARGIN > driftAllowance) {
                    return clear()
                }
                cache.values[column] = reduced
            }
        }
        val y = checkNotNull(duals)
        // The paused proposal can read this shared vector even if one of the later row updates is rejected.
        val next = workspace.boundChange
        row.forEachStored { i, rho ->
            val change = step * rho
            val value = y[i] + change
            if (!value.isFinite() || maxOf(abs(y[i]), abs(change)) * ROUNDING_MARGIN > driftAllowance) {
                return clear()
            }
            next[i] = value
        }
        val updated = if (borrowedDuals) {
            // Fallible checks above leave the parent vector untouched.
            work.add(y.size)
            y.copyInto(workspace.dualValues).also {
                duals = it
                borrowedDuals = false
            }
        } else y
        row.forEachStored { i, _ -> updated[i] = next[i] }
        cache?.set(leaving, -step)
        cache?.set(entering, 0.0)
        updates++
    }

    private class Columns(size: Int) {
        val values = DoubleArray(size)
        private val stamps = IntArray(size)
        private var generation = 0

        fun refresh() {
            if (generation == Int.MAX_VALUE) {
                stamps.fill(0)
                generation = 0
            }
            generation++
        }

        fun contains(column: Int): Boolean = stamps[column] == generation

        fun set(column: Int, value: Double) {
            stamps[column] = generation
            values[column] = value
        }
    }

    private companion object {
        const val REFRESH_INTERVAL = 8
        const val PIVOT_RELATIVE_ERROR = 1e-7
        const val ROUNDING_MARGIN = 1.0e-14
    }
}
