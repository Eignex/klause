package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.util.collections.GenerationMarks
import kotlin.math.abs

@Suppress("LongParameterList")
internal class DualReducedCostPricing(
    basis: SimplexBasisLifecycle,
    private val workspace: SimplexWorkspace,
    private val costPerturbation: SimplexCostPerturbation,
    private val operations: SimplexPhasePricing,
    private val observations: SimplexObservations,
    private val work: LpWork,
    private val tolerance: Double,
) {
    private val basicVar = basis.basicVar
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
        if (cache != null && status[column] != VarStatus.BASIC) cache.set(column, reduced)
        return reduced
    }

    // y' = y + step * rho, with step = d(entering) / (rho * A(entering)). Keep the same update on known reduced
    // costs so a column first priced after this pivot can use y' directly. A negative `touched` signals a dense
    // `pivotRowEntries` array spanning all `status.size` columns. `rowEntryBound` upper-bounds `max_j |entries[j]|`;
    // when `(1 + |step| * rowEntryBound) * ROUNDING_MARGIN` stays within a small share of the remaining drift budget,
    // cached prices update branchlessly without per-column drift divisions.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    fun advance(
        row: IndexedVector,
        rowNorm: Double,
        rowEntryBound: Double,
        epoch: Int,
        touched: Int,
        entering: Int,
        leavingRow: Int,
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
        val absStep = abs(step)
        val stepScale = if (absStep > 1.0) absStep else 1.0
        val leavingResidual = abs(entries[leaving] - 1.0)
        val baseDrift = (absStep * pivotError) / stepScale + leavingResidual +
            absStep * rowNorm * ROUNDING_MARGIN
        if (!step.isFinite() || !spikePivot.isFinite() ||
            pivotError > abs(alpha) * pivotRelativeError(tolerance) ||
            (touched >= 0 && workspace.columnEpochs[leaving] != epoch) ||
            !baseDrift.isFinite() || baseDrift > remainingDrift
        ) return clear()

        if (step == 0.0) {
            // Dual-degenerate pivot: y' = y and every nonbasic reduced cost is unchanged.
            work.add(1L)
            cache.remove(entering)
            cache.set(leaving, 0.0)
            accumulatedDrift += baseDrift
            updates++
            return
        }

        work.add((if (touched < 0) status.size else touched).toLong() + 2L * row.count)
        val y = checkNotNull(duals)
        // Stage `y'` into `boundChange` before touching `y` so a rejected update leaves the shared duals intact.
        val next = workspace.boundChange
        val remainingAfterBase = remainingDrift - baseDrift
        val maxDualRatio = stageDualUpdate(row, y, next, step, remainingAfterBase / ROUNDING_MARGIN)
        if (maxDualRatio < 0.0) return clear()
        val maxDualDrift = maxDualRatio * ROUNDING_MARGIN
        if (baseDrift + maxDualDrift > remainingDrift) return clear()

        // `entering` becomes basic right after this pivot; removing it before the column walk keeps basic columns
        // out of `cache` and avoids per-column entering/leaving exclusions.
        cache.remove(entering)

        val totalDrift = advanceColumns(
            cache, epoch, touched, step, absStep, stepScale, leavingRow, leaving, entering, rowEntryBound,
            baseDrift, remainingDrift, remainingAfterBase, maxDualRatio, maxDualDrift,
        )
        if (!totalDrift.isFinite() || totalDrift > remainingDrift) return clear()

        row.forEachStored { i, _ -> y[i] = next[i] }
        cache.set(leaving, -step)
        accumulatedDrift += totalDrift
        updates++
    }

    // A dense row or a long touched list visits the basis and the cache separately. A short list
    // measures the basic leak while updating the touched prices. Nonfinite drift discards the cache.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    private fun advanceColumns(
        cache: Columns,
        epoch: Int,
        touched: Int,
        step: Double,
        absStep: Double,
        stepScale: Double,
        leavingRow: Int,
        leaving: Int,
        entering: Int,
        rowEntryBound: Double,
        baseDrift: Double,
        remainingDrift: Double,
        remainingAfterBase: Double,
        maxDualRatio: Double,
        maxDualDrift: Double,
    ): Double {
        val entries = workspace.pivotRowEntries
        val maxChange = absStep * rowEntryBound
        val maxChangeFinite = maxChange.isFinite()
        val fastColumnDrift = (1.0 + maxChange) * CARRIED_PRICE_FAST_DRIFT_SAFETY * ROUNDING_MARGIN
        val fastColumnOk = maxChangeFinite &&
            cache.maxAbs + maxChange <= CARRIED_PRICE_MAX_FAST_VALUE &&
            fastColumnDrift.isFinite() &&
            fastColumnDrift <= maxOf(maxDualDrift, remainingAfterBase * CARRIED_PRICE_FAST_DRIFT_BUDGET_SHARE) &&
            baseDrift + maxOf(fastColumnDrift, maxDualDrift) <= remainingDrift

        val dense = touched < 0
        val splitWalk = dense || basicVar.size + cache.cachedCount < touched
        val epochs = if (dense) null else workspace.columnEpochs
        var leak = 0.0
        if (splitWalk || fastColumnOk) {
            val maxEntry = if (splitWalk) {
                maxBasicEntry(entries, epochs, epoch, leavingRow)
            } else {
                updateTouchedFast(cache, entries, touched, leaving, step)
            }
            leak = basicLeak(maxEntry, absStep, stepScale)
            val minimum = baseDrift + leak + maxDualDrift
            if (!leak.isFinite() || minimum > remainingDrift) return Double.NaN
            if (!maxChangeFinite && !allProductsFinite(entries, touched, step, leaving, entering)) return Double.NaN
            if (cache.cachedCount == 0) return minimum
            if (fastColumnOk) {
                val drift = baseDrift + leak + maxOf(fastColumnDrift, maxDualDrift)
                if (drift <= remainingDrift) {
                    if (epochs == null) updateDenseFast(cache, entries, step)
                    else if (splitWalk) updateCachedSparseFast(cache, entries, epochs, epoch, step)
                    cache.recordMaxAbs((cache.maxAbs + maxChange) * CARRIED_PRICE_FAST_DRIFT_SAFETY)
                    return drift
                }
                // Only dense pricing retries a refused fast estimate with per-column ratios.
                if (!dense) return Double.NaN
            }
        }
        return checkedDrift(
            cache, entries, epochs, epoch, if (splitWalk) -1 else touched, leaving, entering, step, absStep, stepScale,
            maxChangeFinite, baseDrift, remainingAfterBase, leak, maxDualRatio, maxDualDrift,
        )
    }

    @Suppress("ReturnCount")
    private fun stageDualUpdate(
        row: IndexedVector,
        y: DoubleArray,
        next: DoubleArray,
        step: Double,
        maxAllowedRatio: Double,
    ): Double {
        var maxDualRatio = 0.0
        row.forEachStored { i, rho ->
            val yi = y[i]
            val change = step * rho
            val value = yi + change
            if (!value.isFinite()) return -1.0
            maxDualRatio = roundingRatio(yi, change, abs(value), maxDualRatio, maxAllowedRatio)
            if (maxDualRatio < 0.0) return -1.0
            next[i] = value
        }
        return maxDualRatio
    }

    private fun basicLeak(maxBasicEntry: Double, absStep: Double, stepScale: Double): Double {
        if (!maxBasicEntry.isFinite()) return Double.NaN
        val basicChange = absStep * maxBasicEntry
        return if (basicChange.isFinite()) basicChange / stepScale else Double.NaN
    }

    @Suppress("ReturnCount")
    private fun maxBasicEntry(entries: DoubleArray, epochs: IntArray?, epoch: Int, leavingRow: Int): Double {
        var maxEntry = 0.0
        for (i in basicVar.indices) {
            if (i == leavingRow) continue
            val col = basicVar[i]
            if (epochs != null && epochs[col] != epoch) continue
            val a = abs(entries[col])
            if (!(a <= maxEntry)) {
                if (!a.isFinite()) return Double.NaN
                maxEntry = a
            }
        }
        return maxEntry
    }

    private fun updateDenseFast(cache: Columns, entries: DoubleArray, step: Double) {
        val count = cache.cachedCount
        val values = cache.values
        if (count * CARRIED_PRICE_DENSE_SCAN_DIVISOR >= values.size) {
            // Sequential branchless AXPY over all slots (uncached slots stay unmarked and are overwritten on miss),
            // letting the JIT vectorize the update when cache occupancy is high.
            for (column in values.indices) {
                values[column] -= step * entries[column]
            }
        } else {
            val cols = cache.cachedCols
            for (i in 0 until count) {
                val column = cols[i]
                values[column] -= step * entries[column]
            }
        }
    }

    private fun updateCachedSparseFast(
        cache: Columns,
        entries: DoubleArray,
        epochs: IntArray,
        epoch: Int,
        step: Double,
    ) {
        val cols = cache.cachedCols
        val values = cache.values
        val count = cache.cachedCount
        for (i in 0 until count) {
            val column = cols[i]
            if (epochs[column] == epoch) values[column] -= step * entries[column]
        }
    }

    @Suppress("NestedBlockDepth", "ReturnCount")
    private fun updateTouchedFast(
        cache: Columns,
        entries: DoubleArray,
        touched: Int,
        leaving: Int,
        step: Double,
    ): Double {
        val touchedCols = workspace.touchedColumns
        val values = cache.values
        var maxBasicEntry = 0.0
        for (i in 0 until touched) {
            val column = touchedCols[i]
            if (cache.contains(column)) {
                values[column] -= step * entries[column]
            } else if (status[column] == VarStatus.BASIC && column != leaving) {
                val a = abs(entries[column])
                if (!(a <= maxBasicEntry)) {
                    if (!a.isFinite()) return Double.NaN
                    maxBasicEntry = a
                }
            }
        }
        return maxBasicEntry
    }

    private fun roundingRatio(
        previous: Double,
        change: Double,
        magnitude: Double,
        current: Double,
        limit: Double,
    ): Double {
        if (change == 0.0) return current
        val scale = if (magnitude > 1.0) magnitude else 1.0
        val numerator = maxOf(abs(previous), abs(change))
        if (numerator <= current * scale) return current
        val ratio = numerator / scale
        return if (ratio > limit) -1.0 else ratio
    }

    // A negative touched count restricts this pass to cached prices. Otherwise basic entries
    // tighten the ratio budget as they are encountered in the touched list.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun checkedDrift(
        cache: Columns,
        entries: DoubleArray,
        epochs: IntArray?,
        epoch: Int,
        touched: Int,
        leaving: Int,
        entering: Int,
        step: Double,
        absStep: Double,
        stepScale: Double,
        maxChangeFinite: Boolean,
        baseDrift: Double,
        remainingAfterBase: Double,
        initialLeak: Double,
        initialRatio: Double,
        maxDualDrift: Double,
    ): Double {
        val cachedOnly = touched < 0
        val cols = if (cachedOnly) cache.cachedCols else workspace.touchedColumns
        val count = if (cachedOnly) cache.cachedCount else touched
        val values = cache.values
        var maxBasicEntry = 0.0
        var leak = initialLeak
        var maxRatio = initialRatio
        var maxAllowedRatio = (remainingAfterBase - leak) / ROUNDING_MARGIN
        var maxAbsAfter = cache.maxAbs
        for (i in 0 until count) {
            val column = cols[i]
            if (cachedOnly && epochs != null && epochs[column] != epoch) continue
            val entry = entries[column]
            if (cachedOnly || cache.contains(column)) {
                if (cachedOnly && entry == 0.0) continue
                val value = values[column]
                val change = step * entry
                val reduced = value - change
                if (!reduced.isFinite()) {
                    cache.markDirtyNonFinite()
                    return Double.NaN
                }
                val absReduced = abs(reduced)
                if (absReduced > maxAbsAfter) maxAbsAfter = absReduced
                maxRatio = roundingRatio(value, change, absReduced, maxRatio, maxAllowedRatio)
                if (maxRatio < 0.0) return Double.NaN
                values[column] = reduced
            } else if (column != leaving && column != entering) {
                if (!maxChangeFinite && entry != 0.0 && !(step * entry).isFinite()) return Double.NaN
                if (status[column] == VarStatus.BASIC) {
                    val a = abs(entry)
                    if (!(a <= maxBasicEntry)) {
                        if (!a.isFinite()) return Double.NaN
                        maxBasicEntry = a
                        leak = basicLeak(maxBasicEntry, absStep, stepScale)
                        val budget = remainingAfterBase - leak
                        if (!leak.isFinite() || budget < 0.0 || maxRatio * ROUNDING_MARGIN > budget) return Double.NaN
                        maxAllowedRatio = budget / ROUNDING_MARGIN
                    }
                }
            }
        }
        cache.recordMaxAbs(maxAbsAfter)
        return baseDrift + leak + maxOf(maxRatio * ROUNDING_MARGIN, maxDualDrift)
    }

    private fun allProductsFinite(
        entries: DoubleArray,
        touched: Int,
        step: Double,
        leaving: Int,
        entering: Int,
    ): Boolean {
        val columns = workspace.touchedColumns
        val count = if (touched < 0) entries.size else touched
        for (i in 0 until count) {
            val column = if (touched < 0) i else columns[i]
            if (column == leaving || column == entering) continue
            val entry = entries[column]
            if (entry != 0.0 && !(step * entry).isFinite()) return false
        }
        return true
    }

    private class Columns(size: Int) {
        val values = DoubleArray(size)
        val cachedCols = IntArray(size)
        private val positions = IntArray(size)
        private val fresh = GenerationMarks(size)
        var cachedCount: Int = 0
            private set
        var maxAbs: Double = 0.0
            private set
        private var dirtyNonFinite = false

        fun refresh() {
            fresh.clear()
            cachedCount = 0
            if (dirtyNonFinite || maxAbs > CARRIED_PRICE_MAX_RETAINED_VALUE) {
                values.fill(0.0)
                dirtyNonFinite = false
            }
            maxAbs = 0.0
        }

        fun contains(column: Int): Boolean = column in fresh

        fun set(column: Int, value: Double) {
            if (fresh.add(column)) {
                positions[column] = cachedCount
                cachedCols[cachedCount++] = column
            }
            values[column] = value
            val mag = abs(value)
            if (!(mag <= maxAbs)) maxAbs = mag
        }

        fun remove(column: Int) {
            if (column !in fresh) return
            fresh.remove(column)
            val index = positions[column]
            val last = cachedCols[--cachedCount]
            cachedCols[index] = last
            positions[last] = index
        }

        fun recordMaxAbs(bound: Double) {
            if (!(bound <= maxAbs)) maxAbs = bound
        }

        fun markDirtyNonFinite() {
            dirtyNonFinite = true
        }
    }
}
