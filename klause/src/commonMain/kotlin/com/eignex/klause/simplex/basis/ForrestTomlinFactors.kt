package com.eignex.klause.simplex.basis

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
    private val positionOf: IntArray,
) {
    constructor(factors: LuFactors) : this(
        BasisTriangularMatrix(factors.upper),
        BasisTriangularMatrix(factors.upperTranspose),
        factors.upper.nnz,
        mutableListOf(),
        factors.upper.nnz,
        0,
        DoubleArray(factors.upper.rows) { j -> factors.upper[j, j] },
        IntArray(factors.upper.rows) { it },
    )

    private val n = upper.columns.size
    private val column = BasisWorkspace(n)
    private val row = BasisWorkspace(n)
    private val multipliers = BasisWorkspace(n)
    private val heap = IntArray(n)
    private var heapSize = 0
    private val rowEdits by lazy(LazyThreadSafetyMode.NONE) { SliceEdits(transpose.columns) }
    private val columnEdits by lazy(LazyThreadSafetyMode.NONE) { SliceEdits(upper.columns) }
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
        val copiedOrder = upper.order.copyOf()
        if (!copiedOrder.contentEquals(transpose.order)) return null
        return try {
            fun copy(columns: Array<BasisSlice>): Array<BasisSlice> = Array(columns.size) { i ->
                if (i % 128 == 0 && cancelled()) throw CopyStopped()
                columns[i]
            }
            val copiedUpper = BasisTriangularMatrix(copy(upper.columns), copiedOrder)
            val copiedTranspose = BasisTriangularMatrix(copy(transpose.columns), copiedOrder)
            val copiedTransforms = mutableListOf<ForrestTomlinRow>()
            for (i in transforms.indices) {
                if (i % 128 == 0 && cancelled()) return null
                val transform = transforms[i]
                copiedTransforms.add(ForrestTomlinRow(transform.pivot, transform.entries))
            }
            if (cancelled()) return null
            ForrestTomlinFactors(
                copiedUpper,
                copiedTranspose,
                initialEntries,
                copiedTransforms,
                upperEntries,
                transformEntries,
                diagonal.copyOf(),
                positionOf.copyOf(),
            )
        } catch (_: CopyStopped) {
            null
        }
    }

    private class CopyStopped : RuntimeException()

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

    // Work counters of the update in progress, reported in [lastUpdateWork] whether or not it publishes.
    private var columnProducts = 0L
    private var rowProducts = 0L
    private var copiedEntries = 0L

    // Each pass of [update] is its own method: one body holding every loop is compiled again for each loop it
    // enters on-stack, at the cost of the whole body each time.
    fun update(pivot: Int, spike: BasisWorkspace, tolerance: Double): Boolean {
        column.clear()
        row.clear()
        multipliers.clear()
        columnProducts = 0L
        rowProducts = 0L
        copiedEntries = 0L
        var published = false
        lastUpdateWork = null
        try {
            published = prepareAndPublishUpdate(pivot, spike, tolerance)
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

    private fun prepareAndPublishUpdate(pivot: Int, spike: BasisWorkspace, tolerance: Double): Boolean {
        scatterSpike(spike)
        stageRowsWithSpike(pivot)
        row.load(rowEdits[pivot])
        val order = upper.order
        val position = positionOf[pivot]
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
        val nextOrder = pivotMovedLast(order, position, pivot)
        val transform = ForrestTomlinRow(pivot, compact(multipliers))
        val entries = upperEntries + columnEdits.entryChange()
        val report = ForrestTomlinWork(
            columnProducts,
            rowProducts,
            copiedEntries,
            entries,
            transformEntries + transform.entries.count,
        )
        // Forks share the slices but own their index arrays. Replacements become visible together.
        transforms.add(transform)
        columnEdits.publish()
        rowEdits.publish()
        upper.order = nextOrder
        transpose.order = nextOrder
        for (k in position until n) positionOf[nextOrder[k]] = k
        diagonal[pivot] = diag
        upperEntries = entries
        transformEntries = report.transformEntries
        lastUpdateWork = report
        return true
    }

    // The spike column `U * spike` in [column].
    private fun scatterSpike(spike: BasisWorkspace) {
        for (k in 0 until spike.count) {
            val j = spike.indices[k]
            val value = spike.values[j]
            if (value == 0.0) continue
            column.scatter(value, upper.columns[j])
            columnProducts += upper.columns[j].count
        }
    }

    // The row view with [pivot]'s entry in every touched row replaced by the spike's.
    private fun stageRowsWithSpike(pivot: Int) {
        val oldColumn = upper.columns[pivot]
        for (k in oldColumn.offset until oldColumn.offset + oldColumn.count) {
            val i = oldColumn.indices[k]
            val next = column.values[i]
            if (oldColumn.values[k] != next) {
                val replacement = replace(transpose.columns[i], pivot, next)
                rowEdits[i] = replacement
                copiedEntries += replacement.count
            }
        }
        for (k in 0 until column.count) {
            val i = column.indices[k]
            val next = column.values[i]
            if (next == 0.0 || rowEdits.contains(i)) continue
            val existing = transpose.columns[i]
            if (existing[pivot] != next) {
                val replacement = replace(existing, pivot, next)
                rowEdits[i] = replacement
                copiedEntries += replacement.count
            }
        }
    }

    // Eliminate the pivot row past its position in [order], visiting only reached columns in order.
    private fun eliminateSpikeRow(position: Int) {
        heapSize = 0
        for (k in 0 until row.count) {
            val j = row.indices[k]
            if (positionOf[j] > position) pushHeap(j)
        }
        while (heapSize > 0) {
            val j = popHeap()
            val value = row.values[j]
            if (value == 0.0) continue
            val multiplier = value / diagonal[j]
            multipliers.set(j, multiplier)
            val factorRow = rowEdits[j]
            val beforeCount = row.count
            row.scatter(-multiplier, factorRow)
            rowProducts += factorRow.count
            // The eliminated entry is structural zero, independent of division roundoff.
            row.set(j, 0.0)
            for (idx in beforeCount until row.count) {
                val added = row.indices[idx]
                if (positionOf[added] > position) pushHeap(added)
            }
        }
    }

    private fun pushHeap(column: Int) {
        var child = heapSize++
        val key = positionOf[column]
        while (child > 0) {
            val parent = (child - 1) ushr 1
            val parentCol = heap[parent]
            if (positionOf[parentCol] <= key) break
            heap[child] = parentCol
            child = parent
        }
        heap[child] = column
    }

    private fun popHeap(): Int {
        val top = heap[0]
        val last = heap[--heapSize]
        if (heapSize > 0) {
            val key = positionOf[last]
            var parent = 0
            val half = heapSize ushr 1
            while (parent < half) {
                var child = (parent shl 1) + 1
                val right = child + 1
                if (right < heapSize && positionOf[heap[right]] < positionOf[heap[child]]) {
                    child = right
                }
                val childCol = heap[child]
                if (key <= positionOf[childCol]) break
                heap[parent] = childCol
                parent = child
            }
            heap[parent] = last
        }
        return top
    }

    // The column view with [pivot]'s column replaced by the spike and its row cleared from reached columns.
    private fun stageColumnsWithSpike(pivot: Int) {
        val compacted = compact(column)
        columnEdits[pivot] = compacted
        copiedEntries += compacted.count
        val oldPivotRow = transpose.columns[pivot]
        for (k in oldPivotRow.offset until oldPivotRow.offset + oldPivotRow.count) {
            val j = oldPivotRow.indices[k]
            if (j == pivot) continue
            val previous = upper.columns[j]
            if (previous[pivot] != 0.0) {
                val replacement = replace(previous, pivot, 0.0)
                columnEdits[j] = replacement
                copiedEntries += replacement.count
            }
        }
    }

    private class SliceEdits(private val published: Array<BasisSlice>) {
        private val replacements = arrayOfNulls<BasisSlice>(published.size)
        private val touched = IntArray(published.size)
        private var size = 0

        fun contains(index: Int): Boolean = replacements[index] != null

        operator fun get(index: Int): BasisSlice = replacements[index] ?: published[index]

        operator fun set(index: Int, slice: BasisSlice) {
            if (replacements[index] == null) touched[size++] = index
            replacements[index] = slice
        }

        fun entryChange(): Int {
            var change = 0
            for (slot in 0 until size) {
                val index = touched[slot]
                change += get(index).count - published[index].count
            }
            return change
        }

        fun publish() {
            for (slot in 0 until size) {
                val index = touched[slot]
                published[index] = get(index)
            }
        }

        fun clear() {
            for (slot in 0 until size) replacements[touched[slot]] = null
            size = 0
        }
    }

    private fun pivotMovedLast(order: IntArray, position: Int, pivot: Int): IntArray {
        val nextOrder = order.copyOf()
        for (k in position until n - 1) nextOrder[k] = order[k + 1]
        nextOrder[n - 1] = pivot
        return nextOrder
    }

    private fun replace(slice: BasisSlice, index: Int, value: Double): BasisSlice {
        val previous = slice[index]
        val count = slice.count + (if (value == 0.0) 0 else 1) - (if (previous == 0.0) 0 else 1)
        val indices = IntArray(count)
        val values = DoubleArray(count)
        var out = 0
        var inserted = false
        for (k in slice.offset until slice.offset + slice.count) {
            val i = slice.indices[k]
            if (!inserted && i >= index) {
                if (value != 0.0) {
                    indices[out] = index
                    values[out++] = value
                }
                inserted = true
            }
            if (i != index) {
                indices[out] = i
                values[out++] = slice.values[k]
            }
        }
        if (!inserted && value != 0.0) {
            indices[out] = index
            values[out] = value
        }
        return BasisSlice(indices, values)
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

// [entries] owns its compacted arrays and never changes, so forks share it directly.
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
        work.scatter(-value, entries)
        lastWork = entries.count.toLong()
        return lastWork
    }
}
