package com.eignex.klause.simplex.basis

import com.eignex.klause.util.SparseSlices
import com.eignex.koblas.DenseVector
import com.eignex.koblas.SparseMatrix
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.lowerBoundInt

internal data class TriangularSolveWork(
    val sparse: Boolean,
    val reached: Int,
    val reachEntries: Long,
    val pivotVisits: Int,
    val arithmeticEntries: Long,
)

// Exclusive scratch storage. Membership survives exact cancellation until clear; no tolerance dropping.
// Arithmetic is unchecked: a nonfinite value persists through every later sum, product and quotient by a
// finite factor entry, so one check of the result catches it, and a nonzero product that underflows to
// zero is below any tolerance the simplex applies.
internal class BasisWorkspace(val size: Int) {
    val values = DoubleArray(size)
    val dense: DenseVector = DenseVector.wrap(values)
    val indices = IntArray(size)
    private val marks = IntArray(size)
    var count = 0
        private set

    fun set(i: Int, value: Double) {
        if (marks[i] == 0) {
            marks[i] = 1
            indices[count++] = i
        }
        values[i] = value
    }

    fun clear() {
        SparseSlices.clearTouched(indices, 0, count, values, marks)
        count = 0
    }

    fun scatter(alpha: Double, slice: BasisSlice, start: Int = 0, length: Int = slice.count) {
        require(start >= 0 && length >= 0 && start.toLong() + length <= slice.count)
        val offset = slice.offset.toLong() + start
        require(offset >= 0 && offset + length <= slice.indices.size && offset + length <= slice.values.size)
        require(slice.values !== values && slice.indices !== indices)
        // Bounds are checked on access, not cached for mutable slice buffers. Private marks register each
        // slot once, so dimension-sized support cannot overflow, even after cancellation or repeated indices.
        for (k in offset.toInt() until offset.toInt() + length) {
            val i = slice.indices[k]
            set(i, values[i] + alpha * slice.values[k])
        }
    }

    fun requireFinite() {
        for (k in 0 until count) {
            if (!values[indices[k]].isFinite()) throw BasisArithmeticException("nonfinite basis arithmetic")
        }
    }

    fun load(slice: BasisSlice) {
        clear()
        // Factor slices are finite by construction; identity scatter only copies them into an empty workspace.
        count = SparseSlices.scatterAxpy(
            1.0, slice.indices, slice.offset, slice.values, slice.offset, slice.count,
            values, marks, 1, indices, 0, count,
        )
    }

    fun load(vector: IndexedVector, position: IntArray? = null) {
        clear()
        vector.forEachStored { i, value ->
            require(value.isFinite()) { "nonfinite right-hand side" }
            if (value != 0.0) set(position?.get(i) ?: i, value)
        }
    }

    // A nonfinite result leaves [vector] untouched.
    fun write(vector: IndexedVector, order: IntArray? = null) {
        try {
            requireFinite()
            vector.clear()
            for (k in 0 until count) {
                val i = indices[k]
                val value = values[i]
                if (value != 0.0) vector.store(order?.get(i) ?: i, value)
            }
        } finally {
            clear()
        }
    }
}

// Owns reach scratch and structural copies; numerical values belong to the enclosing factor cache.
internal class BasisReachWorkspace(val size: Int) {
    val seen = BooleanArray(size)
    val reached = IntArray(size)
    val stack = IntArray(size)
    val cursor = IntArray(size)
    val postorder = IntArray(size)
}

// CSC edges run from a solved column to its dependent rows. Reverse DFS postorder is a solve order: the
// symbolic reach of J. R. Gilbert and T. Peierls, "Sparse partial pivoting in time proportional to arithmetic
// operations", SIAM J. Sci. Stat. Comput. 9(5), 1988, https://doi.org/10.1137/0909058.
internal class HyperSparseSolve(
    private val matrix: BasisTriangularMatrix,
    private val lower: Boolean,
    private val unitDiagonal: Boolean,
    private val densityThreshold: Double = 0.2,
    private val reachWorkspace: BasisReachWorkspace = BasisReachWorkspace(matrix.columns.size),
) {
    constructor(
        matrix: SparseMatrix,
        lower: Boolean,
        unitDiagonal: Boolean,
        densityThreshold: Double = 0.2,
        reachWorkspace: BasisReachWorkspace = BasisReachWorkspace(matrix.rows),
    ) : this(BasisTriangularMatrix(matrix), lower, unitDiagonal, densityThreshold, reachWorkspace)

    private val n = matrix.columns.size
    private var reachCount = 0
    private var postCount = 0
    private var reachEntries = 0L
    var lastWork: TriangularSolveWork? = null
        private set

    init {
        require(reachWorkspace.size == n)
        require(densityThreshold.isFinite() && densityThreshold in 0.0..1.0)
    }

    fun solve(work: BasisWorkspace, expectedDensity: Double): TriangularSolveWork {
        require(work.size == n)
        require(expectedDensity.isFinite() && expectedDensity in 0.0..1.0)
        reachCount = 0
        postCount = 0
        reachEntries = 0
        lastWork = null
        var sparse = false
        var visits = 0
        var arithmetic = 0L
        try {
            sparse = expectedDensity <= densityThreshold && reach(work)
            if (sparse) {
                for (k in postCount - 1 downTo 0) {
                    visits++
                    arithmetic += eliminate(reachWorkspace.postorder[k], work)
                }
            } else {
                for (k in 0 until n) {
                    visits++
                    arithmetic += eliminate(matrix.order[if (lower) k else n - 1 - k], work)
                }
            }
            return TriangularSolveWork(sparse, reachCount, reachEntries, visits, arithmetic).also { lastWork = it }
        } catch (failure: BasisArithmeticException) {
            lastWork = TriangularSolveWork(sparse, reachCount, reachEntries, visits, arithmetic)
            throw failure
        }
    }

    private fun reach(work: BasisWorkspace): Boolean {
        val seen = reachWorkspace.seen
        val reached = reachWorkspace.reached
        val stack = reachWorkspace.stack
        val cursor = reachWorkspace.cursor
        val postorder = reachWorkspace.postorder
        try {
            for (k in 0 until work.count) {
                val root = work.indices[k]
                if (work.values[root] == 0.0 || seen[root]) continue
                var depth = 0
                stack[0] = root
                cursor[0] = 0
                seen[root] = true
                reached[reachCount++] = root
                while (depth >= 0) {
                    if (reachCount > densityThreshold * n) return false
                    val j = stack[depth]
                    if (cursor[depth] == matrix.columns[j].count) {
                        postorder[postCount++] = j
                        depth--
                        continue
                    }
                    val column = matrix.columns[j]
                    val entry = column.offset + cursor[depth]++
                    reachEntries++
                    val i = column.indices[entry]
                    if (i == j || column.values[entry] == 0.0 || seen[i]) continue
                    seen[i] = true
                    reached[reachCount++] = i
                    depth++
                    stack[depth] = i
                    cursor[depth] = 0
                }
            }
            return true
        } finally {
            for (k in 0 until reachCount) seen[reached[k]] = false
        }
    }

    private fun eliminate(j: Int, work: BasisWorkspace): Long {
        val rhs = work.values[j]
        if (rhs == 0.0) return 0
        val column = matrix.columns[j]
        // The diagonal is a solve, not a scatter contribution. CSC support is sorted.
        val offset = column.offset
        val diagonal = if (unitDiagonal) {
            var split = 0
            while (split < column.count && column.indices[offset + split] < j) split++
            split
        } else {
            column.indices.lowerBoundInt(j, offset, offset + column.count) - offset
        }
        val hasDiagonal = diagonal < column.count && column.indices[offset + diagonal] == j
        val pivot = if (unitDiagonal) 1.0 else if (hasDiagonal) column.values[offset + diagonal] else 0.0
        val value = rhs / pivot
        work.scatter(-value, column, length = diagonal)
        val after = diagonal + if (hasDiagonal) 1 else 0
        work.scatter(-value, column, start = after, length = column.count - after)
        work.set(j, value)
        val entries = (diagonal + column.count - after).toLong()
        return entries
    }
}

internal class BasisSlice(
    val indices: IntArray,
    val values: DoubleArray,
    val offset: Int = 0,
    val count: Int = indices.size,
) {
    operator fun get(index: Int): Double {
        val found = indices.binarySearchInt(index, offset, offset + count)
        return if (found < 0) 0.0 else values[found]
    }
}

internal class BasisTriangularMatrix(var columns: Array<BasisSlice>, var order: IntArray) {
    constructor(matrix: SparseMatrix) : this(slices(matrix), IntArray(matrix.rows) { it }) {
        require(matrix.rows == matrix.cols)
    }

    companion object {
        private fun slices(matrix: SparseMatrix): Array<BasisSlice> {
            val pointers = matrix.copyColumnPointers()
            val indices = matrix.copyRowIndices()
            return Array(matrix.cols) { j ->
                BasisSlice(indices, matrix.values, pointers[j], pointers[j + 1] - pointers[j])
            }
        }
    }
}
