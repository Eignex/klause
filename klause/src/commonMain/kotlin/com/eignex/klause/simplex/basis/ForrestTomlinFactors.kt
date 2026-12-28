package com.eignex.klause.simplex.basis

import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.abs

internal data class ForrestTomlinWork(
    val columnProducts: Long,
    val rowProducts: Long,
    val copiedEntries: Long,
    val upperEntries: Int,
    val transformEntries: Int,
)

// Forrest-Tomlin update of the LU factors: J. J. H. Forrest and J. A. Tomlin, "Updated triangular factors of the
// basis to maintain sparsity in the product form simplex method", Math. Program. 2, 1972,
// https://doi.org/10.1007/BF01584548.
// T L^-1 P B Q0 = V; V(order, order) is triangular. Labels are initial LU coordinates.
// Row transforms multiply on the left, so their transposes apply in reverse order in BTRAN.
internal class ForrestTomlinFactors private constructor(
    val upper: BasisTriangularMatrix,
    val transpose: BasisTriangularMatrix,
    private val initialEntries: Int,
    private val transforms: MutableList<ForrestTomlinRow>,
    upperEntries: Int,
    transformEntries: Int,
    val diagonal: DoubleArray,
    private var customPositionOf: IntArray?,
) {
    constructor(factors: LuFactors) : this(
        BasisTriangularMatrix(factors.upper),
        BasisTriangularMatrix(factors.upperTranspose),
        factors.upper.nnz,
        mutableListOf(),
        factors.upper.nnz,
        0,
        DoubleArray(factors.upper.rows) { j -> factors.upper[j, j] },
        null,
    )

    private val n = upper.size
    private val column by lazy(LazyThreadSafetyMode.NONE) { BasisWorkspace(n) }
    private val row by lazy(LazyThreadSafetyMode.NONE) { BasisWorkspace(n) }
    private val multipliers by lazy(LazyThreadSafetyMode.NONE) { BasisWorkspace(n) }
    private val heap by lazy(LazyThreadSafetyMode.NONE) { IntArray(n) }
    private var heapSize = 0
    private val rowEdits by lazy(LazyThreadSafetyMode.NONE) { SliceEdits(transpose) }
    private val columnEdits by lazy(LazyThreadSafetyMode.NONE) { SliceEdits(upper) }
    private fun positionAt(col: Int): Int = customPositionOf?.get(col) ?: col
    var upperEntries = upperEntries
        private set
    var transformEntries = transformEntries
        private set
    val updateCount: Int get() = transforms.size
    var lastUpdateWork: ForrestTomlinWork? = null
        private set
    var lastSolveEntries = 0L
        private set

    fun fork(cancelled: () -> Boolean): ForrestTomlinFactors? {
        if (cancelled()) return null
        if (!upper.orderEquals(transpose)) return null
        val copiedOrder = upper.orderCopy()
        val copiedUpper = upper.fork(cancelled, copiedOrder) ?: return null
        val copiedTranspose = transpose.fork(cancelled, copiedOrder) ?: return null
        val copiedTransforms = mutableListOf<ForrestTomlinRow>()
        for (i in transforms.indices) {
            if (i % 128 == 0 && cancelled()) return null
            val transform = transforms[i]
            copiedTransforms.add(ForrestTomlinRow(transform.pivot, transform.entries))
        }
        if (cancelled()) return null
        return ForrestTomlinFactors(
            copiedUpper,
            copiedTranspose,
            initialEntries,
            copiedTransforms,
            upperEntries,
            transformEntries,
            diagonal.copyOf(),
            customPositionOf?.copyOf(),
        )
    }

    fun forward(work: BasisWorkspace): Long {
        lastSolveEntries = 0
        for (i in transforms.indices) {
            val transform = transforms[i]
            lastSolveEntries = saturatedAdd(lastSolveEntries, transform.entries.count.toLong())
            transform.forward(work)
        }
        return lastSolveEntries
    }

    // A concurrent FTRAN owns its meter. The owner cannot edit rows until both solves join.
    fun forwardReadOnly(work: BasisWorkspace): Long {
        var entries = 0L
        for (i in transforms.indices) entries = saturatedAdd(entries, transforms[i].forward(work))
        return entries
    }

    fun backward(work: BasisWorkspace): Long {
        lastSolveEntries = 0
        for (i in transforms.size - 1 downTo 0) {
            val transform = transforms[i]
            try {
                transform.transpose(work)
            } finally {
                lastSolveEntries = saturatedAdd(lastSolveEntries, transform.lastWork)
            }
        }
        return lastSolveEntries
    }

    fun fillAdvice(factor: Double): Boolean = upperEntries.toDouble() + transformEntries > factor * initialEntries

    // Work counters of the update in progress, reported in `lastUpdateWork` whether or not it publishes.
    private var columnProducts = 0L
    private var rowProducts = 0L
    private var copiedEntries = 0L

    // Each pass of `update` is its own method: one body holding every loop is compiled again for each loop it
    // enters on-stack, at the cost of the whole body each time.
    fun update(pivot: Int, spike: BasisWorkspace, tolerance: Double): Boolean =
        runUpdate(pivot, spike, precomputedColumn = null, tolerance)

    fun updateWithPrecomputedColumn(pivot: Int, precomputedColumn: BasisWorkspace, tolerance: Double): Boolean =
        runUpdate(pivot, spike = null, precomputedColumn = precomputedColumn, tolerance)

    private fun runUpdate(
        pivot: Int,
        spike: BasisWorkspace?,
        precomputedColumn: BasisWorkspace?,
        tolerance: Double,
    ): Boolean {
        column.clear()
        row.clear()
        multipliers.clear()
        columnProducts = 0L
        rowProducts = 0L
        copiedEntries = 0L
        var published = false
        lastUpdateWork = null
        try {
            published = prepareAndPublishUpdate(pivot, spike, precomputedColumn, tolerance)
            return published
        } catch (_: ArithmeticException) {
            return false
        } finally {
            if (!published) {
                lastUpdateWork = ForrestTomlinWork(
                    columnProducts,
                    rowProducts,
                    copiedEntries,
                    upperEntries,
                    transformEntries,
                )
            }
            rowEdits.clear()
            columnEdits.clear()
        }
    }

    @Suppress("LongMethod", "ReturnCount")
    private fun prepareAndPublishUpdate(
        pivot: Int,
        spike: BasisWorkspace?,
        precomputedColumn: BasisWorkspace?,
        tolerance: Double,
    ): Boolean {
        if (precomputedColumn != null) {
            column.copyFrom(precomputedColumn)
            columnProducts += column.count
        } else {
            scatterSpike(checkNotNull(spike))
        }
        stageRowsWithSpike(pivot)
        val pivotRowEdit = rowEdits.overrideOrNull(pivot)
        if (pivotRowEdit != null) {
            row.load(pivotRowEdit)
        } else {
            row.load(
                transpose.baseIndices, transpose.baseValues, transpose.baseOffset(pivot), transpose.baseCount(pivot),
            )
        }
        val position = positionAt(pivot)
        eliminateSpikeRow(position)
        column.requireFinite()
        multipliers.requireFinite()
        val diag = row.values[pivot]
        if (!diag.isFinite() || diag == 0.0 || abs(diag) < tolerance) return false
        // Solves divide by the diagonal, so its reciprocal must be representable.
        if (!(1.0 / diag).isFinite()) return false
        rowEdits[pivot] = BasisSlice(intArrayOf(pivot), doubleArrayOf(diag))
        copiedEntries++
        column.set(pivot, diag)
        stageColumnsWithSpike(pivot)
        val transform = ForrestTomlinRow(pivot, compact(multipliers))
        val entries = upperEntries + columnEdits.entryChange()
        val report = ForrestTomlinWork(
            columnProducts,
            rowProducts,
            copiedEntries,
            entries,
            transformEntries + transform.entries.count,
        )
        // Forks share immutable slices and base CSC arrays, and own their override maps and orders.
        transforms.add(transform)
        columnEdits.publish()
        rowEdits.publish()
        val nextOrder = upper.moveOrderToLastInPlace(position, pivot)
        transpose.shareOrderFrom(upper)
        val positions = customPositionOf ?: IntArray(n) { it }.also { customPositionOf = it }
        for (k in position until n) positions[nextOrder[k]] = k
        diagonal[pivot] = diag
        upperEntries = entries
        transformEntries = report.transformEntries
        lastUpdateWork = report
        return true
    }

    // The spike column `U * spike` in `column`.
    private fun scatterSpike(spike: BasisWorkspace) {
        for (k in 0 until spike.count) {
            val j = spike.indices[k]
            val value = spike.values[j]
            if (value == 0.0) continue
            val override = upper.overrideOrNull(j)
            val colCount = override?.count ?: upper.baseCount(j)
            column.scatterUnchecked(
                value,
                override?.indices ?: upper.baseIndices,
                override?.values ?: upper.baseValues,
                override?.offset ?: upper.baseOffset(j),
                colCount,
            )
            columnProducts += colCount
        }
    }

    // The row view with `pivot`'s entry in every touched row replaced by the spike's.
    private fun stageRowsWithSpike(pivot: Int) {
        val oldOverride = upper.overrideOrNull(pivot)
        val oldIndices = oldOverride?.indices ?: upper.baseIndices
        val oldValues = oldOverride?.values ?: upper.baseValues
        val oldOffset = oldOverride?.offset ?: upper.baseOffset(pivot)
        val oldCount = oldOverride?.count ?: upper.baseCount(pivot)
        for (k in oldOffset until oldOffset + oldCount) {
            val i = oldIndices[k]
            val next = column.values[i]
            if (oldValues[k] != next) {
                val replacement = replaceRowEntry(i, pivot, next)
                rowEdits[i] = replacement
                copiedEntries += replacement.count
            }
        }
        for (k in 0 until column.count) {
            val i = column.indices[k]
            val next = column.values[i]
            if (next == 0.0 || rowEdits.contains(i)) continue
            if (transpose.entry(i, pivot) != next) {
                val replacement = replaceRowEntry(i, pivot, next)
                rowEdits[i] = replacement
                copiedEntries += replacement.count
            }
        }
    }

    private fun replaceRowEntry(rowIndex: Int, pivot: Int, value: Double): BasisSlice {
        val override = transpose.overrideOrNull(rowIndex)
        return replace(
            override?.indices ?: transpose.baseIndices,
            override?.values ?: transpose.baseValues,
            override?.offset ?: transpose.baseOffset(rowIndex),
            override?.count ?: transpose.baseCount(rowIndex),
            pivot,
            value,
        )
    }

    // Eliminate the pivot row past its position in `order`, visiting only reached columns in order.
    private fun eliminateSpikeRow(position: Int) {
        heapSize = 0
        for (k in 0 until row.count) {
            val j = row.indices[k]
            if (positionAt(j) > position) pushHeap(j)
        }
        while (heapSize > 0) {
            val j = popHeap()
            val value = row.values[j]
            if (value == 0.0) continue
            val multiplier = value / diagonal[j]
            multipliers.set(j, multiplier)
            val override = rowEdits.overrideOrNull(j)
            val factorIndices = override?.indices ?: transpose.baseIndices
            val factorValues = override?.values ?: transpose.baseValues
            val factorOffset = override?.offset ?: transpose.baseOffset(j)
            val factorCount = override?.count ?: transpose.baseCount(j)
            val beforeCount = row.count
            row.scatterUnchecked(-multiplier, factorIndices, factorValues, factorOffset, factorCount)
            rowProducts += factorCount
            // The eliminated entry is structural zero, independent of division roundoff.
            row.set(j, 0.0)
            for (idx in beforeCount until row.count) {
                val added = row.indices[idx]
                if (positionAt(added) > position) pushHeap(added)
            }
        }
    }

    private fun pushHeap(column: Int) {
        var child = heapSize++
        val key = positionAt(column)
        while (child > 0) {
            val parent = (child - 1) ushr 1
            val parentCol = heap[parent]
            if (positionAt(parentCol) <= key) break
            heap[child] = parentCol
            child = parent
        }
        heap[child] = column
    }

    private fun popHeap(): Int {
        val top = heap[0]
        val last = heap[--heapSize]
        if (heapSize > 0) {
            val key = positionAt(last)
            var parent = 0
            val half = heapSize ushr 1
            while (parent < half) {
                var child = (parent shl 1) + 1
                val right = child + 1
                if (right < heapSize && positionAt(heap[right]) < positionAt(heap[child])) {
                    child = right
                }
                val childCol = heap[child]
                if (key <= positionAt(childCol)) break
                heap[parent] = childCol
                parent = child
            }
            heap[parent] = last
        }
        return top
    }

    // The column view with `pivot`'s column replaced by the spike and its row cleared from reached columns.
    private fun stageColumnsWithSpike(pivot: Int) {
        val compacted = compact(column)
        columnEdits[pivot] = compacted
        copiedEntries += compacted.count
        val rowOverride = transpose.overrideOrNull(pivot)
        val rowIndices = rowOverride?.indices ?: transpose.baseIndices
        val rowOffset = rowOverride?.offset ?: transpose.baseOffset(pivot)
        val rowCount = rowOverride?.count ?: transpose.baseCount(pivot)
        for (k in rowOffset until rowOffset + rowCount) {
            val j = rowIndices[k]
            if (j == pivot) continue
            val colOverride = upper.overrideOrNull(j)
            val colIndices = colOverride?.indices ?: upper.baseIndices
            val colValues = colOverride?.values ?: upper.baseValues
            val colOffset = colOverride?.offset ?: upper.baseOffset(j)
            val colCount = colOverride?.count ?: upper.baseCount(j)
            val found = colIndices.binarySearchInt(pivot, colOffset, colOffset + colCount)
            if (found >= 0 && colValues[found] != 0.0) {
                val replacement = removeAt(colIndices, colValues, colOffset, colCount, found)
                columnEdits[j] = replacement
                copiedEntries += replacement.count
            }
        }
    }

    private class SliceEdits(private val published: BasisTriangularMatrix) {
        private val replacements = MutableIntObjectMap<BasisSlice>(4)
        private val touched = IntArrayList()

        fun contains(index: Int): Boolean = replacements[index] != null

        fun overrideOrNull(index: Int): BasisSlice? = replacements[index] ?: published.overrideOrNull(index)

        operator fun set(index: Int, slice: BasisSlice) {
            if (replacements[index] == null) touched.add(index)
            replacements.put(index, slice)
        }

        fun entryChange(): Int {
            var change = 0
            for (slot in 0 until touched.size) {
                val index = touched[slot]
                change += checkNotNull(replacements[index]).count - published.columnCount(index)
            }
            return change
        }

        fun publish() {
            for (slot in 0 until touched.size) {
                val index = touched[slot]
                published[index] = checkNotNull(replacements[index])
            }
        }

        fun clear() {
            replacements.clear()
            touched.clear()
        }
    }

    private fun removeAt(
        indices: IntArray,
        values: DoubleArray,
        offset: Int,
        count: Int,
        found: Int,
    ): BasisSlice {
        val newCount = count - 1
        val newIndices = IntArray(newCount)
        val newValues = DoubleArray(newCount)
        val prefix = found - offset
        if (prefix > 0) {
            indices.copyInto(newIndices, 0, offset, found)
            values.copyInto(newValues, 0, offset, found)
        }
        val suffixStart = found + 1
        val end = offset + count
        if (suffixStart < end) {
            indices.copyInto(newIndices, prefix, suffixStart, end)
            values.copyInto(newValues, prefix, suffixStart, end)
        }
        return BasisSlice(newIndices, newValues)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun replace(
        indices: IntArray,
        values: DoubleArray,
        offset: Int,
        count: Int,
        index: Int,
        value: Double,
    ): BasisSlice {
        val end = offset + count
        val found = indices.binarySearchInt(index, offset, end)
        if (found >= 0) {
            if (value == 0.0) return removeAt(indices, values, offset, count, found)
            val newIndices = indices.copyOfRange(offset, end)
            val newValues = values.copyOfRange(offset, end)
            newValues[found - offset] = value
            return BasisSlice(newIndices, newValues)
        }
        if (value == 0.0) {
            return BasisSlice(indices.copyOfRange(offset, end), values.copyOfRange(offset, end))
        }
        val insertAt = found.inv()
        val prefix = insertAt - offset
        val newIndices = IntArray(count + 1)
        val newValues = DoubleArray(count + 1)
        if (prefix > 0) {
            indices.copyInto(newIndices, 0, offset, insertAt)
            values.copyInto(newValues, 0, offset, insertAt)
        }
        newIndices[prefix] = index
        newValues[prefix] = value
        if (insertAt < end) {
            indices.copyInto(newIndices, prefix + 1, insertAt, end)
            values.copyInto(newValues, prefix + 1, insertAt, end)
        }
        return BasisSlice(newIndices, newValues)
    }

    private fun compact(work: BasisWorkspace): BasisSlice {
        var count = 0
        for (k in 0 until work.count) {
            if (work.values[work.indices[k]] != 0.0) count++
        }
        val indices = IntArray(count)
        var out = 0
        for (k in 0 until work.count) {
            val i = work.indices[k]
            if (work.values[i] != 0.0) indices[out++] = i
        }
        indices.sort()
        return BasisSlice(indices, DoubleArray(count) { work.values[indices[it]] })
    }
}

// `entries` owns its compacted arrays and never changes, so forks share it directly.
internal class ForrestTomlinRow(val pivot: Int, val entries: BasisSlice) {
    var lastWork = 0L
        private set

    fun forward(work: BasisWorkspace): Long {
        val count = entries.count
        val indices = entries.indices
        val values = entries.values
        val workValues = work.values
        var dot = 0.0
        var k = entries.offset
        val end = k + count
        while (k < end) {
            dot += values[k] * workValues[indices[k]]
            k++
        }
        work.set(pivot, workValues[pivot] - dot)
        return count.toLong()
    }

    fun transpose(work: BasisWorkspace): Long {
        lastWork = 0
        val value = work.values[pivot]
        if (value == 0.0) return 0
        work.scatterUnchecked(-value, entries.indices, entries.values, entries.offset, entries.count)
        lastWork = entries.count.toLong()
        return lastWork
    }
}
