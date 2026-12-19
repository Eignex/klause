package com.eignex.klause.simplex.basis

import com.eignex.util.linalg.SparseMatrix
import kotlin.math.abs

// Dense elimination publishes the same owned triangular representation as sparse LU, so reach,
// updates, numerical quality checks and exact ordering hints keep the sparse contracts.
internal class DenseBasisFactors(private val source: SparseMatrix) {
    private val n = source.rows
    private val matrix = DoubleArray(n * n)
    private val multipliers = DoubleArray(n)
    private val pivotRow = DoubleArray(n)
    private val rowOrder = IntArray(n)
    private var inputEntries = 0
    private var pivots = 0
    private var candidates = 0L
    private var updates = 0L
    private var visits = 0L

    private fun entry(row: Int, col: Int): Double = matrix[row + col * n]

    private fun setEntry(row: Int, col: Int, value: Double) {
        matrix[row + col * n] = value
    }

    fun build(columns: IntArray, policy: LuPivotPolicy): LuBuildResult {
        matrix.fill(0.0)
        visits = matrix.size.toLong() + n
        inputEntries = 0
        pivots = 0
        candidates = 0
        updates = 0
        for (i in 0 until n) rowOrder[i] = i
        for (j in 0 until n) {
            var finite = true
            source.forEachInColumn(columns[j]) { i, value ->
                inputEntries++
                if (!value.isFinite()) finite = false
                setEntry(i, j, value)
            }
            if (!finite) return rejected(LuBuildRejection.NONFINITE_INPUT)
        }
        for (k in 0 until n) {
            var row = k
            for (i in k until n) {
                candidates++
                if (abs(entry(i, k)) > abs(entry(row, k))) row = i
            }
            val pivot = entry(row, k)
            if (pivot == 0.0 || abs(pivot) < policy.absoluteTolerance) {
                return rejected(LuBuildRejection.NO_USABLE_PIVOT)
            }
            if (row != k) swapRows(row, k)
            if (!eliminate(k, pivot)) return rejected(LuBuildRejection.ARITHMETIC_BREAKDOWN)
            pivots++
        }
        val lower = triangular(lower = true)
        val upper = triangular(lower = false)
        val factors = LuFactors(
            columns.copyOf(), IntArray(n) { -1 }, SymbolicLu(rowOrder.copyOf(), IntArray(n) { it }),
            lower, upper, transpose(lower), transpose(upper),
        )
        visits += 4L * n
        val work = work(lower.nnz + upper.nnz)
        return LuBuildResult.Built(factors, work, report(work))
    }

    private fun swapRows(first: Int, second: Int) {
        val row = rowOrder[first]
        rowOrder[first] = rowOrder[second]
        rowOrder[second] = row
        for (j in 0 until n) {
            val offset = j * n
            val value = matrix[first + offset]
            matrix[first + offset] = matrix[second + offset]
            matrix[second + offset] = value
        }
        visits += 2L * n + 2
    }

    private fun eliminate(k: Int, pivot: Double): Boolean {
        multipliers.fill(0.0)
        pivotRow.fill(0.0)
        visits += 2L * n
        val colOffset = k * n
        for (i in k + 1 until n) {
            val before = matrix[i + colOffset]
            val multiplier = before / pivot
            visits++
            if (!multiplier.isFinite()) return false
            matrix[i + colOffset] = multiplier
            multipliers[i] = multiplier
        }
        for (j in k + 1 until n) {
            pivotRow[j] = matrix[k + j * n]
            visits++
        }
        if (k + 1 == n) return true
        val start = k + 1
        val extent = n - start
        updates += extent.toLong() * extent
        for (j in start until n) {
            val pj = pivotRow[j]
            val jOffset = j * n
            for (i in start until n) {
                val updated = matrix[i + jOffset] - multipliers[i] * pj
                matrix[i + jOffset] = updated
                visits++
                if (!updated.isFinite()) return false
            }
        }
        return true
    }

    private fun triangular(lower: Boolean): SparseMatrix {
        var entries = 0
        for (j in 0 until n) {
            val offset = j * n
            for (i in if (lower) j + 1 until n else 0..j) {
                visits++
                if (matrix[i + offset] != 0.0) entries++
            }
        }
        val pointers = IntArray(n + 1)
        val rows = IntArray(entries)
        val values = DoubleArray(entries)
        var at = 0
        for (j in 0 until n) {
            val offset = j * n
            for (i in if (lower) j + 1 until n else 0..j) {
                visits++
                val value = matrix[i + offset]
                if (value != 0.0) {
                    rows[at] = i
                    values[at++] = value
                }
            }
            pointers[j + 1] = at
        }
        return SparseMatrix.wrap(n, n, pointers, rows, values)
    }

    private fun transpose(source: SparseMatrix): SparseMatrix {
        visits += 3L * n + 2L * source.nnz
        return source.transpose()
    }

    private fun work(entries: Int = 0) = LuBuildWork(
        inputEntries, pivots, 0, n, candidates, 0, updates, 0, entries, visits,
    )

    private fun report(work: LuBuildWork) = LuBuildReport(false, false, false, null, null, work, dense = true)

    private fun rejected(reason: LuBuildRejection): LuBuildResult {
        val work = work()
        return LuBuildResult.Rejected(reason, work, report(work))
    }
}
