package com.eignex.klause.simplex.basis

import com.eignex.klause.util.heapInsert
import com.eignex.klause.util.heapRemoveLeast
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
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
    private val rowEdits by lazy(LazyThreadSafetyMode.NONE) { RowEdits(transpose) }
    private val columnEdits by lazy(LazyThreadSafetyMode.NONE) { ColumnEdits() }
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
        // The pivot row is discarded after elimination. Its incoming coefficient belongs only in scratch.
        row.set(pivot, column.values[pivot])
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
        val entries = upperEntries + columnEdits.entryChange
        // Forks share immutable slices and base CSC arrays, and own their override maps and orders.
        transforms.add(transform)
        columnEdits.publish(upper)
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

    // The spike column `U * spike` in `column`.
    private fun scatterSpike(spike: BasisWorkspace) {
        for (k in 0 until spike.count) {
            val j = spike.indices[k]
            val value = spike.values[j]
            if (value == 0.0) continue
            val edited = upper.readOverride(j)
            if (edited == null) {
                val count = upper.baseCount(j)
                column.scatterUnchecked(value, upper.baseIndices, upper.baseValues, upper.baseOffset(j), count)
                columnProducts += count
            } else {
                column.scatterUnchecked(value, edited.indices, edited.values, edited.offset, edited.count)
                columnProducts += edited.count
            }
        }
    }

    // The row view with `pivot`'s entry in every touched row replaced by the spike's.
    private fun stageRowsWithSpike(pivot: Int) {
        val incoming = column
        upper.forEachEntry(pivot) { i, _ ->
            if (i != pivot && incoming.values[i] == 0.0) stageRow(i, pivot, 0.0)
        }
        for (k in 0 until incoming.count) {
            val i = incoming.indices[k]
            val next = incoming.values[i]
            if (i != pivot && next != 0.0) stageRow(i, pivot, next)
        }
    }

    private fun stageRow(rowIndex: Int, pivot: Int, value: Double) {
        val source = transpose.overrideOrNull(rowIndex) ?: BasisSlice(
            transpose.baseIndices, transpose.baseValues, transpose.baseOffset(rowIndex), transpose.baseCount(rowIndex),
        )
        // A new rightmost coefficient can join the whole row without searching for a leaf to split.
        val replacement = if (pivot > source.lastIndex && value != 0.0) {
            join(source, BasisCoefficient(pivot, value))
        } else {
            replace(source, pivot, value)
        }
        if (replacement === source) return
        rowEdits[rowIndex] = replacement
        if (value != 0.0) copiedEntries++
    }

    private fun scatterRow(index: Int, scale: Double): Int {
        val edited = rowEdits.readOverride(index)
        if (edited != null) {
            row.scatterUnchecked(scale, edited.indices, edited.values, edited.offset, edited.count)
            return edited.count
        }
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
        columnEdits.add(pivot, compacted, upper.columnCount(pivot))
        copiedEntries += compacted.count
        transpose.forEachEntry(pivot) { j, _ ->
            if (j != pivot) clearRowEntry(j, pivot)
        }
    }

    private fun clearRowEntry(columnIndex: Int, pivot: Int) {
        val source = upper.overrideOrNull(columnIndex)
        if (source == null) {
            val count = upper.baseCount(columnIndex)
            val slice = removeEntry(upper.baseIndices, upper.baseValues, upper.baseOffset(columnIndex), count, pivot)
            columnEdits.add(columnIndex, slice, count)
        } else {
            val remaining = source.count - 1
            val replacement = removeFromColumn(source, pivot, remaining)
                ?: compactWithout(columnIndex, pivot, remaining)
            columnEdits.add(columnIndex, replacement, source.count)
        }
    }

    // Between replacements every leaf shares one buffer. Check it on the descent to the deletion,
    // returning null to repack a private buffer when discarded entries outnumber survivors.
    private fun removeFromColumn(source: BasisColumn, pivot: Int, remaining: Int): BasisColumn? {
        if (source is BasisSlice) {
            val indices = source.indices
            return if (indices !== upper.baseIndices && indices.size - remaining > remaining) {
                null
            } else {
                removeEntry(indices, source.values, source.offset, source.count, pivot)
            }
        }
        source as JoinedBasisColumn
        // Splitting one leaf or dropping it changes height by at most one, so one rebalance suffices per level.
        return if (pivot <= source.left.lastIndex) {
            removeFromColumn(source.left, pivot, remaining)?.let { left ->
                if (left.count == 0) source.right else balance(left, source.right)
            }
        } else {
            removeFromColumn(source.right, pivot, remaining)?.let { right ->
                if (right.count == 0) source.left else balance(source.left, right)
            }
        }
    }

    private fun removeEntry(indices: IntArray, values: DoubleArray, start: Int, count: Int, pivot: Int): BasisColumn {
        val end = start + count
        val found = findEntry(indices, start, end, pivot)
        return when {
            count == 1 -> emptySlice
            found == start -> BasisSlice(indices, values, start + 1, count - 1)
            found == end - 1 -> BasisSlice(indices, values, start, count - 1)
            else -> JoinedBasisColumn(
                BasisSlice(indices, values, start, found - start),
                BasisSlice(indices, values, found + 1, end - found - 1),
            )
        }
    }

    private fun compactWithout(columnIndex: Int, pivot: Int, remaining: Int): BasisSlice {
        val indices = IntArray(remaining)
        val values = DoubleArray(remaining)
        var out = 0
        upper.forEachEntry(columnIndex) { i, value ->
            if (i != pivot) {
                indices[out] = i
                values[out++] = value
            }
        }
        copiedEntries += remaining
        return BasisSlice(indices, values)
    }

    // The pivot and the other columns in its published row are distinct and never read during elimination.
    private class ColumnEdits {
        private val touched = IntArrayList()
        private val replacements = mutableListOf<BasisColumn>()
        var entryChange = 0
            private set

        fun add(index: Int, replacement: BasisColumn, previousCount: Int) {
            touched.add(index)
            replacements.add(replacement)
            entryChange += replacement.count - previousCount
        }

        fun publish(upper: BasisTriangularMatrix) {
            for (slot in replacements.indices) upper[touched[slot]] = replacements[slot]
        }

        fun clear(): Long {
            val cleared = replacements.size.toLong()
            replacements.clear()
            touched.clear()
            entryChange = 0
            return cleared
        }
    }

    private class RowEdits(private val published: BasisTriangularMatrix) {
        private val replacements = arrayOfNulls<BasisColumn>(published.size)
        private val touched = IntArrayList()

        // A staged row is scattered at most once and must never displace a published read view on rejection.
        private val scratch = BasisReadBuffer()

        fun readOverride(index: Int): BasisReadBuffer? {
            val staged = replacements[index] ?: return published.readOverride(index)
            return scratch.pack(staged)
        }

        operator fun set(index: Int, slice: BasisColumn) {
            touched.add(index)
            replacements[index] = slice
        }

        fun publish() {
            for (slot in 0 until touched.size) {
                val index = touched[slot]
                published[index] = checkNotNull(replacements[index])
            }
        }

        fun clear(): Long {
            val cleared = touched.size.toLong()
            for (slot in 0 until touched.size) replacements[touched[slot]] = null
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

    private fun replace(source: BasisColumn, index: Int, value: Double): BasisColumn {
        if (source is JoinedBasisColumn) {
            return if (index <= source.left.lastIndex) {
                val left = replace(source.left, index, value)
                if (left === source.left) source else join(left, source.right)
            } else {
                val right = replace(source.right, index, value)
                if (right === source.right) source else join(source.left, right)
            }
        }
        if (source is BasisSlice) return replaceInSlice(source, index, value)
        source as BasisCoefficient
        return when {
            value == 0.0 -> if (index == source.index) emptySlice else source
            index < source.index -> JoinedBasisColumn(BasisCoefficient(index, value), source)
            index > source.index -> JoinedBasisColumn(source, BasisCoefficient(index, value))
            value == source.value -> source
            else -> BasisCoefficient(index, value)
        }
    }

    private fun replaceInSlice(source: BasisSlice, index: Int, value: Double): BasisColumn {
        val start = source.offset
        val end = start + source.count
        val found = findEntry(source.indices, start, end, index)
        if (found >= 0 && source.values[found] == value) return source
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
    // keep the recursion logarithmic, and neither a failed update nor a fork can change a published slice.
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
