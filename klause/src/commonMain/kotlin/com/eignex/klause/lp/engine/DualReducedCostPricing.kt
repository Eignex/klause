package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.UNIT_ROUNDOFF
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
    private var lastBasicLeak = 0.0
    private var lastColumnDrift = 0.0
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

        val maxChange = absStep * rowEntryBound
        val maxChangeFinite = maxChange.isFinite()
        val fastColumnDrift = (1.0 + maxChange) * FAST_DRIFT_SAFETY * ROUNDING_MARGIN
        val fastColumnOk = maxChangeFinite &&
            cache.maxAbs + maxChange <= MAX_FAST_CACHED_VALUE &&
            fastColumnDrift.isFinite() &&
            fastColumnDrift <= maxOf(maxDualDrift, remainingAfterBase * CARRIED_PRICE_FAST_DRIFT_BUDGET_SHARE) &&
            baseDrift + maxOf(fastColumnDrift, maxDualDrift) <= remainingDrift

        val ok = if (touched < 0) {
            advanceDense(
                cache, entries, step, absStep, stepScale, leavingRow, leaving, entering,
                maxChange, maxChangeFinite, fastColumnDrift, fastColumnOk,
                baseDrift, remainingDrift, maxDualRatio, maxDualDrift,
            )
        } else {
            advanceSparse(
                cache, entries, epoch, touched, step, absStep, stepScale, leavingRow, leaving, entering,
                maxChange, maxChangeFinite, fastColumnDrift, fastColumnOk,
                baseDrift, remainingDrift, remainingAfterBase, maxDualRatio, maxDualDrift,
            )
        }
        if (!ok) return clear()

        val totalDrift = baseDrift + lastBasicLeak + maxOf(lastColumnDrift, maxDualDrift)
        if (!totalDrift.isFinite() || totalDrift > remainingDrift) return clear()

        row.forEachStored { i, _ -> y[i] = next[i] }
        cache.set(leaving, -step)
        accumulatedDrift += totalDrift
        updates++
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun advanceDense(
        cache: Columns,
        entries: DoubleArray,
        step: Double,
        absStep: Double,
        stepScale: Double,
        leavingRow: Int,
        leaving: Int,
        entering: Int,
        maxChange: Double,
        maxChangeFinite: Boolean,
        fastColumnDrift: Double,
        fastColumnOk: Boolean,
        baseDrift: Double,
        remainingDrift: Double,
        maxDualRatio: Double,
        maxDualDrift: Double,
    ): Boolean {
        val maxBasicLeak = basicLeak(maxBasicEntry(entries, null, 0, leavingRow), absStep, stepScale)
        if (!maxBasicLeak.isFinite() || baseDrift + maxBasicLeak + maxDualDrift > remainingDrift) return false
        lastBasicLeak = maxBasicLeak

        if (cache.cachedCount == 0) {
            if (!maxChangeFinite && !allProductsFinite(entries, -1, step, leaving, entering)) return false
            lastColumnDrift = 0.0
            return true
        }
        if (fastColumnOk && baseDrift + maxBasicLeak + maxOf(fastColumnDrift, maxDualDrift) <= remainingDrift) {
            updateDenseFast(cache, entries, step)
            cache.recordMaxAbs((cache.maxAbs + maxChange) * FAST_DRIFT_SAFETY)
            lastColumnDrift = fastColumnDrift
            return true
        }
        if (!maxChangeFinite && !allProductsFinite(entries, -1, step, leaving, entering)) return false
        val maxColRatio = updateCachedExact(
            cache, entries, null, 0, step, maxDualRatio, (remainingDrift - baseDrift - maxBasicLeak) / ROUNDING_MARGIN,
        )
        if (maxColRatio < 0.0) return false
        lastColumnDrift = maxColRatio * ROUNDING_MARGIN
        return true
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun advanceSparse(
        cache: Columns,
        entries: DoubleArray,
        epoch: Int,
        touched: Int,
        step: Double,
        absStep: Double,
        stepScale: Double,
        leavingRow: Int,
        leaving: Int,
        entering: Int,
        maxChange: Double,
        maxChangeFinite: Boolean,
        fastColumnDrift: Double,
        fastColumnOk: Boolean,
        baseDrift: Double,
        remainingDrift: Double,
        remainingAfterBase: Double,
        maxDualRatio: Double,
        maxDualDrift: Double,
    ): Boolean {
        val epochs = workspace.columnEpochs
        val splitWalk = basicVar.size + cache.cachedCount < touched
        if (fastColumnOk) {
            val maxBasicEntry = if (splitWalk) {
                maxBasicEntry(entries, epochs, epoch, leavingRow)
            } else {
                updateTouchedFast(cache, entries, touched, leaving, step)
            }
            val maxBasicLeak = basicLeak(maxBasicEntry, absStep, stepScale)
            val colDrift = if (cache.cachedCount == 0) 0.0 else fastColumnDrift
            if (!maxBasicLeak.isFinite() || baseDrift + maxBasicLeak + maxOf(colDrift, maxDualDrift) > remainingDrift) {
                return false
            }
            if (splitWalk && cache.cachedCount > 0) updateCachedSparseFast(cache, entries, epochs, epoch, step)
            if (cache.cachedCount > 0) cache.recordMaxAbs((cache.maxAbs + maxChange) * FAST_DRIFT_SAFETY)
            lastBasicLeak = maxBasicLeak
            lastColumnDrift = colDrift
            return true
        }
        if (splitWalk) {
            if (!maxChangeFinite && !allProductsFinite(entries, touched, step, leaving, entering)) return false
            val maxBasicLeak = basicLeak(maxBasicEntry(entries, epochs, epoch, leavingRow), absStep, stepScale)
            if (!maxBasicLeak.isFinite() || baseDrift + maxBasicLeak + maxDualDrift > remainingDrift) return false
            lastBasicLeak = maxBasicLeak
            if (cache.cachedCount == 0) {
                lastColumnDrift = 0.0
                return true
            }
            val maxColRatio = updateCachedExact(
                cache, entries, epochs, epoch, step,
                maxDualRatio, (remainingDrift - baseDrift - maxBasicLeak) / ROUNDING_MARGIN,
            )
            if (maxColRatio < 0.0) return false
            lastColumnDrift = maxColRatio * ROUNDING_MARGIN
            return true
        }
        return updateTouchedExact(
            cache, entries, touched, leaving, entering, step, absStep, stepScale,
            maxChangeFinite, remainingAfterBase, maxDualRatio,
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
            if (change != 0.0) {
                val absValue = abs(value)
                val scale = if (absValue > 1.0) absValue else 1.0
                val absYi = abs(yi)
                val absChange = abs(change)
                val numer = if (absYi > absChange) absYi else absChange
                if (numer > maxDualRatio * scale) {
                    maxDualRatio = numer / scale
                    if (maxDualRatio > maxAllowedRatio) return -1.0
                }
            }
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

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun updateCachedExact(
        cache: Columns,
        entries: DoubleArray,
        epochs: IntArray?,
        epoch: Int,
        step: Double,
        initialRatio: Double,
        maxAllowedRatio: Double,
    ): Double {
        val cols = cache.cachedCols
        val values = cache.values
        val count = cache.cachedCount
        var maxRatio = initialRatio
        var maxAbsAfter = cache.maxAbs
        for (i in 0 until count) {
            val column = cols[i]
            if (epochs != null && epochs[column] != epoch) continue
            val entry = entries[column]
            if (entry != 0.0) {
                val value = values[column]
                val change = step * entry
                val reduced = value - change
                if (!reduced.isFinite()) {
                    cache.markDirtyNonFinite()
                    return -1.0
                }
                val absReduced = abs(reduced)
                if (absReduced > maxAbsAfter) maxAbsAfter = absReduced
                if (change != 0.0) {
                    val scale = if (absReduced > 1.0) absReduced else 1.0
                    val absValue = abs(value)
                    val absChange = abs(change)
                    val numer = if (absValue > absChange) absValue else absChange
                    if (numer > maxRatio * scale) {
                        maxRatio = numer / scale
                        if (maxRatio > maxAllowedRatio) return -1.0
                    }
                }
                values[column] = reduced
            }
        }
        cache.recordMaxAbs(maxAbsAfter)
        return maxRatio
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun updateTouchedExact(
        cache: Columns,
        entries: DoubleArray,
        touched: Int,
        leaving: Int,
        entering: Int,
        step: Double,
        absStep: Double,
        stepScale: Double,
        maxChangeFinite: Boolean,
        remainingAfterBase: Double,
        initialRatio: Double,
    ): Boolean {
        val touchedCols = workspace.touchedColumns
        val values = cache.values
        var maxBasicEntry = 0.0
        var maxBasicLeak = 0.0
        var maxRatio = initialRatio
        var maxAllowedRatio = remainingAfterBase / ROUNDING_MARGIN
        var maxAbsAfter = cache.maxAbs
        for (i in 0 until touched) {
            val column = touchedCols[i]
            val entry = entries[column]
            if (cache.contains(column)) {
                val value = values[column]
                val change = step * entry
                val reduced = value - change
                if (!reduced.isFinite()) {
                    cache.markDirtyNonFinite()
                    return false
                }
                val absReduced = abs(reduced)
                if (absReduced > maxAbsAfter) maxAbsAfter = absReduced
                if (change != 0.0) {
                    val scale = if (absReduced > 1.0) absReduced else 1.0
                    val absValue = abs(value)
                    val absChange = abs(change)
                    val numer = if (absValue > absChange) absValue else absChange
                    if (numer > maxRatio * scale) {
                        maxRatio = numer / scale
                        if (maxRatio > maxAllowedRatio) return false
                    }
                }
                values[column] = reduced
            } else if (column != leaving && column != entering) {
                if (!maxChangeFinite && entry != 0.0 && !(step * entry).isFinite()) return false
                if (status[column] == VarStatus.BASIC) {
                    val a = abs(entry)
                    if (!(a <= maxBasicEntry)) {
                        if (!a.isFinite()) return false
                        maxBasicEntry = a
                        maxBasicLeak = basicLeak(maxBasicEntry, absStep, stepScale)
                        val budget = remainingAfterBase - maxBasicLeak
                        if (!maxBasicLeak.isFinite() || budget < 0.0 || maxRatio * ROUNDING_MARGIN > budget) {
                            return false
                        }
                        maxAllowedRatio = budget / ROUNDING_MARGIN
                    }
                }
            }
        }
        cache.recordMaxAbs(maxAbsAfter)
        lastBasicLeak = maxBasicLeak
        lastColumnDrift = maxRatio * ROUNDING_MARGIN
        return true
    }

    @Suppress("NestedBlockDepth", "ReturnCount")
    private fun allProductsFinite(
        entries: DoubleArray,
        touched: Int,
        step: Double,
        leaving: Int,
        entering: Int,
    ): Boolean {
        if (touched < 0) {
            for (column in entries.indices) {
                if (column != leaving && column != entering) {
                    val entry = entries[column]
                    if (entry != 0.0 && !(step * entry).isFinite()) return false
                }
            }
        } else {
            val touchedCols = workspace.touchedColumns
            for (i in 0 until touched) {
                val column = touchedCols[i]
                if (column != leaving && column != entering) {
                    val entry = entries[column]
                    if (entry != 0.0 && !(step * entry).isFinite()) return false
                }
            }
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
            if (dirtyNonFinite || maxAbs > MAX_RETAINED_CACHED_VALUE) {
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

    private companion object {
        // Binary64 rounding factor `> 1 / (1 - u) + MIN_NORMAL` bounding `max(|v|, |change|) / max(1, |v - change|)`
        // by `(1 + |change|) * FAST_DRIFT_SAFETY` and propagating `maxAbs` across fast updates.
        const val FAST_DRIFT_SAFETY: Double = 1.0 + 4.0 * UNIT_ROUNDOFF

        // Binary64 overflow guard: `maxAbs + maxChange <= Double.MAX_VALUE / 4` guarantees `v - change` stays finite.
        const val MAX_FAST_CACHED_VALUE: Double = Double.MAX_VALUE * 0.25

        // Zero stale slots on `refresh()` if prior cached values exceeded `MAX_FAST_CACHED_VALUE / 4` so uncached
        // slots touched by dense AXPY cannot accumulate into non-finite values across epochs.
        const val MAX_RETAINED_CACHED_VALUE: Double = MAX_FAST_CACHED_VALUE * 0.25
    }
}
