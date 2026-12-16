package com.eignex.klause.simplex.basis

import com.eignex.koblas.KoblasEngine
import com.eignex.koblas.SparseVector
import com.eignex.koblas.koblas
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
) {
    constructor(factors: LuFactors) : this(BasisTriangularMatrix(factors.upper),
        BasisTriangularMatrix(factors.upperTranspose), factors.upper.nnz, mutableListOf(), factors.upper.nnz, 0)

    private val n = upper.columns.size
    private val column = BasisWorkspace(n)
    private val row = BasisWorkspace(n)
    private val multipliers = BasisWorkspace(n)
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
                copiedTransforms.add(ForrestTomlinRow(transform.pivot, transform.entries, transform.vector))
            }
            if (cancelled()) return null
            ForrestTomlinFactors(copiedUpper, copiedTranspose, initialEntries,
                copiedTransforms, upperEntries, transformEntries)
        } catch (_: CopyStopped) {
            null
        }
    }

    private class CopyStopped : RuntimeException()

    fun forward(
        work: BasisWorkspace,
        trace: BasicFtranTrace? = null,
        dot: DiagnosticTransformDot = DiagnosticTransformDot.DEFAULT,
    ): Long {
        lastSolveEntries = 0
        for (i in transforms.indices) {
            val transform = transforms[i]
            try {
                val useScalar = dot == DiagnosticTransformDot.SCALAR ||
                    (dot == DiagnosticTransformDot.FIRST_GAP && i == 31 && transform.pivot == 75)
                transform.forward(work, i, trace, useScalar)
            } finally {
                lastSolveEntries = saturatedAdd(lastSolveEntries, transform.lastWork)
            }
        }
        trace?.publishTransforms()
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
        val position = order.indexOf(pivot)
        eliminateSpikeRow(order, position)
        column.requireFinite()
        multipliers.requireFinite()
        val diagonal = row.values[pivot]
        if (!diagonal.isFinite() || diagonal == 0.0 || abs(diagonal) < tolerance) return false
        // Solves divide by the diagonal, so its reciprocal must be representable.
        if (!(1.0 / diagonal).isFinite()) return false
        rowEdits[pivot] = BasisSlice(intArrayOf(pivot), doubleArrayOf(diagonal))
        copiedEntries++
        column.set(pivot, diagonal)
        stageColumnsWithSpike(pivot)
        val nextOrder = pivotMovedLast(order, position, pivot)
        val transform = ForrestTomlinRow(pivot, compact(multipliers), n)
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

    // The row view with [pivot]'s entry in every row replaced by the spike's.
    private fun stageRowsWithSpike(pivot: Int) {
        for (i in 0 until n) {
            val row = transpose.columns[i]
            if (row[pivot] != column.values[i]) {
                val replacement = replace(row, pivot, column.values[i])
                rowEdits[i] = replacement
                copiedEntries += replacement.count
            }
        }
    }

    // Eliminate the pivot row past its position in [order], recording each row multiplier.
    private fun eliminateSpikeRow(order: IntArray, position: Int) {
        for (k in position + 1 until n) {
            val j = order[k]
            val value = row.values[j]
            if (value == 0.0) continue
            val multiplier = value / upper.columns[j][j]
            multipliers.set(j, multiplier)
            val factorRow = rowEdits[j]
            row.scatter(-multiplier, factorRow)
            rowProducts += factorRow.count
            // The eliminated entry is structural zero, independent of division roundoff.
            row.set(j, 0.0)
        }
    }

    // The column view with [pivot]'s column replaced by the spike and its row cleared elsewhere.
    private fun stageColumnsWithSpike(pivot: Int) {
        for (j in 0 until n) {
            val previous = upper.columns[j]
            val replacement = when {
                j == pivot -> compact(column)
                previous[pivot] != 0.0 -> replace(previous, pivot, 0.0)
                else -> continue
            }
            columnEdits[j] = replacement
            copiedEntries += replacement.count
        }
    }

    private class SliceEdits(private val published: Array<BasisSlice>) {
        private val replacements = arrayOfNulls<BasisSlice>(published.size)
        private val touched = IntArray(published.size)
        private var size = 0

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

// [vector] wraps the compacted [entries], which own their arrays and never change, so forks share it.
internal class ForrestTomlinRow(val pivot: Int, val entries: BasisSlice, val vector: SparseVector) {
    constructor(pivot: Int, entries: BasisSlice, size: Int) :
        this(pivot, entries, SparseVector.wrap(size, entries.indices, entries.values))

    var lastWork = 0L
        private set

    fun forward(work: BasisWorkspace, index: Int, trace: BasicFtranTrace?, useScalar: Boolean): Long {
        lastWork = entries.count.toLong()
        val dot = when {
            trace != null -> trace.transform(index, this, work, koblas.dot(vector, work.dense), useScalar)
            useScalar -> KoblasEngine.scalar.dot(vector, work.dense)
            else -> koblas.dot(vector, work.dense)
        }
        work.set(pivot, work.values[pivot] - dot)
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
