package com.eignex.klause.simplex.basis

import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.measurePrimaryWorkerCost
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
        measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_SCRATCH) {
            column.clear()
            row.clear()
            multipliers.clear()
            columnProducts = 0L
            rowProducts = 0L
            copiedEntries = 0L
        }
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
        }
    }

    private fun prepareAndPublishUpdate(pivot: Int, spike: BasisWorkspace, tolerance: Double): Boolean {
        measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_SPIKE) { scatterSpike(spike) }
        val rows = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_ROWS) {
            rowsWithSpike(pivot).also { row.load(it[pivot]) }
        }
        val order = upper.order
        val position = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_ELIMINATE) {
            order.indexOf(pivot).also { eliminateSpikeRow(rows, order, it) }
        }
        val diagonal = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_VERIFY) {
            column.requireFinite()
            multipliers.requireFinite()
            val value = row.values[pivot]
            if (!value.isFinite() || value == 0.0 || abs(value) < tolerance) return false
            // Solves divide by the diagonal, so its reciprocal must be representable.
            if (!(1.0 / value).isFinite()) return false
            value
        }
        val columns = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_COLUMNS) {
            rows[pivot] = BasisSlice(intArrayOf(pivot), doubleArrayOf(diagonal))
            copiedEntries++
            column.set(pivot, diagonal)
            columnsWithSpike(pivot)
        }
        val nextOrder = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_ORDER_AND_TRANSFORM) {
            pivotMovedLast(order, position, pivot)
        }
        val transform = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_ORDER_AND_TRANSFORM) {
            ForrestTomlinRow(pivot, compact(multipliers), n)
        }
        val entries = measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_COLUMNS) { columns.sumOf { it.count } }
        val report = ForrestTomlinWork(
            columnProducts,
            rowProducts,
            copiedEntries,
            entries,
            transformEntries + transform.entries.count,
        )
        // Forks retain published slices, so updates replace buffers only after the arithmetic is known finite.
        measurePrimaryWorkerCost(PrimaryWorkerStage.UPDATE_PUBLISH) {
            transforms.add(transform)
            upper.columns = columns
            transpose.columns = rows
            upper.order = nextOrder
            transpose.order = nextOrder
            upperEntries = entries
            transformEntries = report.transformEntries
            lastUpdateWork = report
        }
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
    private fun rowsWithSpike(pivot: Int): Array<BasisSlice> {
        val rows = transpose.columns.copyOf()
        for (i in 0 until n) {
            if (rows[i][pivot] != column.values[i]) {
                rows[i] = replace(rows[i], pivot, column.values[i])
                copiedEntries += rows[i].count
            }
        }
        return rows
    }

    // Eliminate the pivot row past its position in [order], recording each row multiplier.
    private fun eliminateSpikeRow(rows: Array<BasisSlice>, order: IntArray, position: Int) {
        for (k in position + 1 until n) {
            val j = order[k]
            val value = row.values[j]
            if (value == 0.0) continue
            val multiplier = value / upper.columns[j][j]
            multipliers.set(j, multiplier)
            row.scatter(-multiplier, rows[j])
            rowProducts += rows[j].count
            // The eliminated entry is structural zero, independent of division roundoff.
            row.set(j, 0.0)
        }
    }

    // The column view with [pivot]'s column replaced by the spike and its row cleared elsewhere.
    private fun columnsWithSpike(pivot: Int): Array<BasisSlice> {
        val columns = upper.columns.copyOf()
        for (j in 0 until n) {
            if (j == pivot) {
                columns[j] = compact(column)
                copiedEntries += columns[j].count
            } else if (columns[j][pivot] != 0.0) {
                columns[j] = replace(columns[j], pivot, 0.0)
                copiedEntries += columns[j].count
            }
        }
        return columns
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

    fun forward(work: BasisWorkspace): Long {
        lastWork = entries.count.toLong()
        work.set(pivot, work.values[pivot] - koblas.dot(vector, work.dense))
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
