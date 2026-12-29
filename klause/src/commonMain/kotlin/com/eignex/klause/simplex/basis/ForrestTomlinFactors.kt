package com.eignex.klause.simplex.basis

import com.eignex.klause.util.heapInsert
import com.eignex.klause.util.heapRemoveLeast
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.abs

internal data class ForrestTomlinWork(
    val columnProducts: Long,
    val rowProducts: Long,
    val copiedEntries: Long,
    val clearedSlices: Long,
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
            try {
                transform.forward(work)
            } finally {
                lastSolveEntries = saturatedAdd(lastSolveEntries, transform.lastWork)
            }
        }
        return lastSolveEntries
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
        lastUpdateWork = null
        try {
            return prepareAndPublishUpdate(pivot, spike, precomputedColumn, tolerance)
        } catch (_: ArithmeticException) {
            return false
        } finally {
            val clearedSlices = rowEdits.clear() + columnEdits.clear()
            lastUpdateWork = ForrestTomlinWork(
                columnProducts,
                rowProducts,
                copiedEntries,
                clearedSlices,
                upperEntries,
                transformEntries,
            )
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
        scatterRow(pivot, 1.0)
        val position = positionAt(pivot)
        eliminateSpikeRow(position)
        column.requireFinite()
        multipliers.requireFinite()
        val diag = row.values[pivot]
        if (!diag.isFinite() || diag == 0.0 || abs(diag) < tolerance) return false
        // Solves divide by the diagonal, so its reciprocal must be representable.
        if (!(1.0 / diag).isFinite()) return false
        rowEdits[pivot] = BasisCoefficient(pivot, diag)
        copiedEntries++
        column.set(pivot, diag)
        stageColumnsWithSpike(pivot)
        val transform = ForrestTomlinRow(pivot, compact(multipliers))
        val entries = upperEntries + columnEdits.entryChange()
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
        transformEntries += transform.entries.count
        return true
    }

    // Only rows can be segmented. Each upper column is compacted or trimmed as a single slice.
    private inline fun readUpperColumn(j: Int, read: (IntArray, DoubleArray, Int, Int) -> Unit) {
        val slice = upper.overrideOrNull(j) as BasisSlice?
        if (slice == null) {
            read(upper.baseIndices, upper.baseValues, upper.baseOffset(j), upper.baseCount(j))
        } else {
            read(slice.indices, slice.values, slice.offset, slice.count)
        }
    }

    // The spike column `U * spike` in `column`.
    private fun scatterSpike(spike: BasisWorkspace) {
        for (k in 0 until spike.count) {
            val j = spike.indices[k]
            val value = spike.values[j]
            if (value == 0.0) continue
            readUpperColumn(j) { indices, values, offset, count ->
                column.scatterUnchecked(value, indices, values, offset, count)
                columnProducts += count
            }
        }
    }

    // The row view with `pivot`'s entry in every touched row replaced by the spike's.
    private fun stageRowsWithSpike(pivot: Int) {
        readUpperColumn(pivot) { indices, values, offset, count ->
            for (k in offset until offset + count) {
                if (values[k] != column.values[indices[k]]) stageRow(indices[k], pivot)
            }
        }
        for (k in 0 until column.count) {
            val i = column.indices[k]
            val next = column.values[i]
            if (next == 0.0 || rowEdits.contains(i)) continue
            if (transpose.entry(i, pivot) != next) stageRow(i, pivot)
        }
    }

    private fun stageRow(rowIndex: Int, pivot: Int) {
        val source = rowEdits.overrideOrNull(rowIndex) ?: BasisSlice(
            transpose.baseIndices, transpose.baseValues, transpose.baseOffset(rowIndex), transpose.baseCount(rowIndex),
        )
        val value = column.values[rowIndex]
        rowEdits[rowIndex] = replace(source, pivot, value)
        if (value != 0.0) copiedEntries++
    }

    private fun scatterRow(index: Int, scale: Double): Int {
        val edited = rowEdits.overrideOrNull(index)
        if (edited != null) return edited.scatterInto(row, scale)
        val count = transpose.baseCount(index)
        row.scatterUnchecked(scale, transpose.baseIndices, transpose.baseValues, transpose.baseOffset(index), count)
        return count
    }

    // Eliminate the pivot row past its position in `order`, visiting only reached columns in order.
    private fun eliminateSpikeRow(position: Int) {
        heapSize = 0
        for (k in 0 until row.count) {
            val j = row.indices[k]
            if (positionAt(j) > position) heapInsert(heap, heapSize++, j, ::positionAt)
        }
        while (heapSize > 0) {
            val j = heapRemoveLeast(heap, heapSize--, ::positionAt)
            val value = row.values[j]
            if (value == 0.0) continue
            val multiplier = value / diagonal[j]
            multipliers.set(j, multiplier)
            val beforeCount = row.count
            rowProducts += scatterRow(j, -multiplier)
            // The eliminated entry is structural zero, independent of division roundoff.
            row.set(j, 0.0)
            for (idx in beforeCount until row.count) {
                val added = row.indices[idx]
                if (positionAt(added) > position) heapInsert(heap, heapSize++, added, ::positionAt)
            }
        }
    }

    // The column view with `pivot`'s column replaced by the spike and its row cleared from reached columns.
    private fun stageColumnsWithSpike(pivot: Int) {
        val compacted = compact(column)
        columnEdits[pivot] = compacted
        copiedEntries += compacted.count
        transpose.forEachEntry(pivot) { j, _ ->
            if (j != pivot) clearRowEntry(j, pivot)
        }
    }

    private fun clearRowEntry(columnIndex: Int, pivot: Int) {
        readUpperColumn(columnIndex) { indices, values, offset, count ->
            val found = findEntry(indices, offset, offset + count, pivot)
            if (found >= 0 && values[found] != 0.0) {
                val replacement = removeAt(indices, values, offset, count, found)
                columnEdits[columnIndex] = replacement
                if (replacement.indices !== indices) copiedEntries += replacement.count
            }
        }
    }

    private class SliceEdits(private val published: BasisTriangularMatrix) {
        private val replacements = MutableIntObjectMap<BasisColumn>(4)
        private val touched = IntArrayList()

        fun contains(index: Int): Boolean = replacements[index] != null

        fun overrideOrNull(index: Int): BasisColumn? = replacements[index] ?: published.overrideOrNull(index)

        operator fun set(index: Int, slice: BasisColumn) {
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

        fun clear(): Long {
            // A dense spike can leave a large table behind for every later sparse pivot.
            var cleared = 0L
            for (slot in 0 until touched.size) {
                if (replacements.remove(touched[slot])) cleared++
            }
            touched.clear()
            return cleared
        }
    }

    private fun findEntry(indices: IntArray, offset: Int, end: Int, index: Int): Int = when {
        offset == end -> offset.inv()
        indices[end - 1] == index -> end - 1
        indices[offset] == index -> offset
        else -> indices.binarySearchInt(index, offset, end)
    }

    private fun removeAt(
        indices: IntArray,
        values: DoubleArray,
        offset: Int,
        count: Int,
        found: Int,
    ): BasisSlice {
        val newCount = count - 1
        val end = offset + count
        if (found == offset || found == end - 1) {
            // Base arrays live with the factors. Compact a private buffer when discarded entries outnumber
            // live ones, so repeated trims copy geometrically less and keep at most one spare per live entry.
            val base = indices === upper.baseIndices
            if (base || indices.size - newCount <= newCount) {
                val start = if (found == offset) offset + 1 else offset
                return BasisSlice(indices, values, start, newCount)
            }
        }
        val newIndices = IntArray(newCount)
        val newValues = DoubleArray(newCount)
        val prefix = found - offset
        if (prefix > 0) {
            indices.copyInto(newIndices, 0, offset, found)
            values.copyInto(newValues, 0, offset, found)
        }
        val suffixStart = found + 1
        if (suffixStart < end) {
            indices.copyInto(newIndices, prefix, suffixStart, end)
            values.copyInto(newValues, prefix, suffixStart, end)
        }
        return BasisSlice(newIndices, newValues)
    }

    private fun replace(source: BasisColumn, index: Int, value: Double): BasisColumn {
        if (source is JoinedBasisColumn) {
            return if (index <= source.left.lastIndex) {
                join(replace(source.left, index, value), source.right)
            } else {
                join(source.left, replace(source.right, index, value))
            }
        }
        if (source is BasisSlice) return replaceInSlice(source, index, value)
        source as BasisCoefficient
        return when {
            value == 0.0 -> if (index == source.index) emptySlice else source
            index < source.index -> JoinedBasisColumn(BasisCoefficient(index, value), source)
            index > source.index -> JoinedBasisColumn(source, BasisCoefficient(index, value))
            else -> BasisCoefficient(index, value)
        }
    }

    private fun replaceInSlice(source: BasisSlice, index: Int, value: Double): BasisColumn {
        val start = source.offset
        val end = start + source.count
        val found = findEntry(source.indices, start, end, index)
        val before = if (found >= 0) found else found.inv()
        val after = if (found >= 0) found + 1 else before
        val prefix = source.window(start, before)
        val suffix = source.window(after, end)
        if (value == 0.0) return join(prefix, suffix)
        return join(join(prefix, BasisCoefficient(index, value)), suffix)
    }

    private fun BasisSlice.window(start: Int, end: Int): BasisSlice = when {
        start == end -> emptySlice
        end - start == count -> this
        else -> BasisSlice(indices, values, start, end - start)
    }

    // Persistent AVL concatenation rebuilds only the spine bordering the edit. Even monotone insertions
    // keep the recursion logarithmic, and neither a failed update nor a fork can change a published row.
    private fun join(left: BasisColumn, right: BasisColumn): BasisColumn = when {
        left.count == 0 -> right
        right.count == 0 -> left
        left.height > right.height + 1 -> {
            left as JoinedBasisColumn
            balance(left.left, join(left.right, right))
        }
        right.height > left.height + 1 -> {
            right as JoinedBasisColumn
            balance(join(left, right.left), right.right)
        }
        else -> JoinedBasisColumn(left, right)
    }

    private fun balance(left: BasisColumn, right: BasisColumn): BasisColumn = when {
        left.height > right.height + 1 -> {
            left as JoinedBasisColumn
            val inner = left.right
            if (inner.height <= left.left.height) {
                JoinedBasisColumn(left.left, JoinedBasisColumn(inner, right))
            } else {
                inner as JoinedBasisColumn
                JoinedBasisColumn(JoinedBasisColumn(left.left, inner.left), JoinedBasisColumn(inner.right, right))
            }
        }
        right.height > left.height + 1 -> {
            right as JoinedBasisColumn
            val inner = right.left
            if (inner.height <= right.right.height) {
                JoinedBasisColumn(JoinedBasisColumn(left, inner), right.right)
            } else {
                inner as JoinedBasisColumn
                JoinedBasisColumn(JoinedBasisColumn(left, inner.left), JoinedBasisColumn(inner.right, right.right))
            }
        }
        else -> JoinedBasisColumn(left, right)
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

private val emptySlice = BasisSlice(intArrayOf(), doubleArrayOf())

// `entries` owns its compacted arrays and never changes, so forks share it directly.
internal class ForrestTomlinRow(val pivot: Int, val entries: BasisSlice) {
    var lastWork = 0L
        private set

    fun forward(work: BasisWorkspace): Long {
        val count = entries.count
        lastWork = count.toLong()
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
        return lastWork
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
