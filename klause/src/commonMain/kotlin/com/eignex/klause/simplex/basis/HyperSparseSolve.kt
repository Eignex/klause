package com.eignex.klause.simplex.basis

import com.eignex.klause.util.SparseSlices
import com.eignex.koblas.SparseMatrix
import com.eignex.util.arrays.binarySearchInt

internal data class TriangularSolveWork(
    val sparse: Boolean,
    val reached: Int,
    val reachEntries: Long,
    val pivotVisits: Int,
    val arithmeticEntries: Long,
)

// Exclusive scratch storage. Membership survives exact cancellation until clear; no tolerance dropping.
internal class BasisWorkspace(val size: Int) {
    val values = DoubleArray(size)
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
            val updated = basisFinite(values[i] + basisProduct(alpha, slice.values[k]))
            set(i, updated)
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

    fun write(vector: IndexedVector, order: IntArray? = null) {
        vector.clear()
        try {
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

    fun solve(
        work: BasisWorkspace, expectedDensity: Double, charge: BasisSolveCharge? = null,
    ): TriangularSolveWork {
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
            sparse = expectedDensity <= densityThreshold && reach(work, charge)
            if (sparse) {
                for (k in postCount - 1 downTo 0) {
                    visits++
                    arithmetic += eliminate(reachWorkspace.postorder[k], work, charge)
                }
            } else {
                for (k in 0 until n) {
                    visits++
                    arithmetic += eliminate(matrix.order[if (lower) k else n - 1 - k], work, charge)
                }
            }
            return TriangularSolveWork(sparse, reachCount, reachEntries, visits, arithmetic).also { lastWork = it }
        } finally {
            if (lastWork == null) lastWork = TriangularSolveWork(sparse, reachCount, reachEntries, visits, arithmetic)
        }
    }

    private fun reach(work: BasisWorkspace, charge: BasisSolveCharge?): Boolean {
        val seen = reachWorkspace.seen
        val reached = reachWorkspace.reached
        val stack = reachWorkspace.stack
        val cursor = reachWorkspace.cursor
        val postorder = reachWorkspace.postorder
        try {
            charge?.pay(work.count.toLong())
            for (k in 0 until work.count) {
                val root = work.indices[k]
                if (work.values[root] == 0.0 || seen[root]) continue
                var depth = 0
                stack[0] = root
                cursor[0] = 0
                charge?.pay(2L + matrix.columns[root].count)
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
                    charge?.pay(2L + matrix.columns[i].count)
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

    private fun eliminate(j: Int, work: BasisWorkspace, charge: BasisSolveCharge?): Long {
        charge?.pay(1L)
        val rhs = work.values[j]
        if (rhs == 0.0) return 0
        val column = matrix.columns[j]
        charge?.pay(1L + 2L * column.count)
        val pivot = if (unitDiagonal) 1.0 else column[j]
        val value = basisQuotient(rhs, pivot)
        // The diagonal is a solve, not a scatter contribution. CSC support is sorted.
        var diagonal = 0
        while (diagonal < column.count && column.indices[column.offset + diagonal] < j) diagonal++
        work.scatter(-value, column, length = diagonal)
        val after = diagonal + if (diagonal < column.count && column.indices[column.offset + diagonal] == j) 1 else 0
        work.scatter(-value, column, start = after, length = column.count - after)
        work.set(j, value)
        val entries = (diagonal + column.count - after).toLong()
        return entries
    }
}

internal fun basisFinite(value: Double): Double {
    if (!value.isFinite()) throw BasisArithmeticException("nonfinite basis arithmetic")
    return value
}

internal fun basisProduct(a: Double, b: Double): Double {
    val result = basisFinite(a * b)
    if (result == 0.0 && a != 0.0 && b != 0.0) throw BasisArithmeticException("basis product underflow")
    return result
}

internal fun basisQuotient(a: Double, b: Double): Double {
    val result = basisFinite(a / b)
    if (result == 0.0 && a != 0.0) throw BasisArithmeticException("basis quotient underflow")
    return result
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

internal class BasisTriangularMatrix(columns: Array<BasisSlice>, order: IntArray) {
    constructor(matrix: SparseMatrix) : this(slices(matrix), IntArray(matrix.rows) { it }) {
        require(matrix.rows == matrix.cols)
    }

    // Published arrays are borrowed by factor forks. Updates install fresh arrays.
    var columns: Array<BasisSlice> = columns
        private set
    var order: IntArray = order
        private set

    fun replace(columns: Array<BasisSlice>, order: IntArray) {
        this.columns = columns
        this.order = order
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
