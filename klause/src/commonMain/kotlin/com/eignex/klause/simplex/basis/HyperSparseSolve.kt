package com.eignex.klause.simplex.basis

import com.eignex.klause.util.SparseSlices
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.linalg.SparseMatrix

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
        SparseSlices.clearTouchedUnchecked(indices, 0, count, values, marks)
        count = 0
    }

    fun scatter(alpha: Double, slice: BasisSlice, start: Int = 0, length: Int = slice.count) {
        require(start >= 0 && length >= 0 && start.toLong() + length <= slice.count)
        val offset = slice.offset.toLong() + start
        require(offset >= 0 && offset + length <= slice.indices.size && offset + length <= slice.values.size)
        scatter(alpha, slice.indices, slice.values, offset.toInt(), length)
    }

    fun scatter(alpha: Double, colIndices: IntArray, colValues: DoubleArray, offset: Int, length: Int) {
        require(offset >= 0 && length >= 0 && offset.toLong() + length <= colIndices.size &&
            offset.toLong() + length <= colValues.size)
        require(colValues !== values && colIndices !== indices)
        // Bounds are checked on access, not cached for mutable slice buffers. Private marks register each
        // slot once, so dimension-sized support cannot overflow, even after cancellation or repeated indices.
        for (k in offset until offset + length) {
            val i = colIndices[k]
            set(i, values[i] + alpha * colValues[k])
        }
    }

    internal fun scatterUnchecked(
        alpha: Double,
        colIndices: IntArray,
        colValues: DoubleArray,
        offset: Int,
        length: Int,
    ) {
        if (length == 0) return
        count = SparseSlices.scatterAxpyUnchecked(
            alpha, colIndices, offset, colValues, offset, length,
            values, marks, 1, indices, 0, count,
        )
    }

    fun requireFinite() {
        for (k in 0 until count) {
            if (!values[indices[k]].isFinite()) throw BasisArithmeticException("nonfinite basis arithmetic")
        }
    }

    fun load(slice: BasisSlice) = load(slice.indices, slice.values, slice.offset, slice.count)

    fun load(colIndices: IntArray, colValues: DoubleArray, offset: Int, count: Int) {
        clear()
        // Factor slices are finite by construction; identity scatter only copies them into an empty workspace.
        this.count = SparseSlices.scatterAxpyUnchecked(
            1.0, colIndices, offset, colValues, offset, count,
            values, marks, 1, indices, 0, this.count,
        )
    }

    fun load(vector: IndexedVector, position: IntArray? = null) {
        clear()
        vector.forEachStored { i, value ->
            require(value.isFinite()) { "nonfinite right-hand side" }
            if (value != 0.0) set(position?.get(i) ?: i, value)
        }
    }

    fun copyFrom(other: BasisWorkspace) {
        if (other === this) return
        clear()
        val otherIndices = other.indices
        val otherValues = other.values
        val otherCount = other.count
        var out = 0
        for (k in 0 until otherCount) {
            val i = otherIndices[k]
            val value = otherValues[i]
            if (value != 0.0) {
                marks[i] = 1
                indices[out++] = i
                values[i] = value
            }
        }
        count = out
    }

    // A nonfinite result leaves `vector` untouched.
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
    private val reachWorkspace: BasisReachWorkspace = BasisReachWorkspace(matrix.size),
) {
    constructor(
        matrix: SparseMatrix,
        lower: Boolean,
        unitDiagonal: Boolean,
        densityThreshold: Double = 0.2,
        reachWorkspace: BasisReachWorkspace = BasisReachWorkspace(matrix.rows),
    ) : this(BasisTriangularMatrix(matrix), lower, unitDiagonal, densityThreshold, reachWorkspace)

    private val n = matrix.size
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
                    arithmetic += eliminate(matrix.orderAt(if (lower) k else n - 1 - k), work)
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
                    val i = nextDependency(j, depth)
                    if (i < 0) {
                        postorder[postCount++] = j
                        depth--
                        continue
                    }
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

    private fun nextDependency(j: Int, depth: Int): Int {
        val override = matrix.overrideOrNull(j)
        val count = override?.count ?: matrix.baseCount(j)
        val offset = override?.offset ?: matrix.baseOffset(j)
        val indices = override?.indices ?: matrix.baseIndices
        val values = override?.values ?: matrix.baseValues
        val cursor = reachWorkspace.cursor
        while (cursor[depth] < count) {
            val entry = offset + cursor[depth]++
            reachEntries++
            val i = indices[entry]
            if (i != j && values[entry] != 0.0 && !reachWorkspace.seen[i]) return i
        }
        return -1
    }

    private fun findDiagonalIndex(colIndices: IntArray, colOffset: Int, colCount: Int, j: Int): Int {
        val lastIndex = colOffset + colCount - 1
        val first = colIndices[colOffset]
        val last = colIndices[lastIndex]
        return when {
            first > j -> colOffset.inv()
            first == j -> colOffset
            last < j -> (colOffset + colCount).inv()
            last == j -> lastIndex
            else -> colIndices.binarySearchInt(j, colOffset, colOffset + colCount)
        }
    }

    private fun eliminate(j: Int, work: BasisWorkspace): Long {
        val rhs = work.values[j]
        if (rhs == 0.0) return 0
        val override = matrix.overrideOrNull(j)
        val colIndices = override?.indices ?: matrix.baseIndices
        val colValues = override?.values ?: matrix.baseValues
        val colOffset = override?.offset ?: matrix.baseOffset(j)
        val colCount = override?.count ?: matrix.baseCount(j)
        if (colCount == 0) {
            work.set(j, if (unitDiagonal) rhs else rhs / 0.0)
            return 0
        }
        val found = findDiagonalIndex(colIndices, colOffset, colCount, j)
        val diagonal = if (found >= 0) found - colOffset else found.inv() - colOffset
        val after = if (found >= 0) diagonal + 1 else diagonal
        val pivot = when {
            unitDiagonal -> 1.0
            found >= 0 -> colValues[found]
            else -> 0.0
        }
        val value = rhs / pivot
        val negValue = -value
        if (diagonal > 0) work.scatterUnchecked(negValue, colIndices, colValues, colOffset, diagonal)
        val tail = colCount - after
        if (tail > 0) work.scatterUnchecked(negValue, colIndices, colValues, colOffset + after, tail)
        work.set(j, value)
        return (diagonal + tail).toLong()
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

// Reads immutable base CSC directly and allocates column overrides and custom orders only on Forrest-Tomlin edits.
internal class BasisTriangularMatrix private constructor(
    val size: Int,
    private val basePointers: IntArray,
    val baseIndices: IntArray,
    val baseValues: DoubleArray,
    private var overrides: MutableIntObjectMap<BasisSlice>?,
    private var customOrder: IntArray?,
) {
    constructor(matrix: SparseMatrix) : this(
        matrix.rows,
        matrix.colPointers,
        matrix.rowIndices,
        matrix.values,
        null,
        null,
    ) {
        require(matrix.rows == matrix.cols)
    }

    fun overrideOrNull(j: Int): BasisSlice? = overrides?.get(j)
    fun baseOffset(j: Int): Int = basePointers[j]
    fun baseCount(j: Int): Int = basePointers[j + 1] - basePointers[j]

    // Reads the entries of column `j` as (indices, values, offset, count) from `override`, or from the base arrays
    // where there is none, without allocating a slice.
    inline fun <R> readColumn(
        j: Int,
        override: BasisSlice? = overrideOrNull(j),
        read: (IntArray, DoubleArray, Int, Int) -> R,
    ): R = read(
        override?.indices ?: baseIndices,
        override?.values ?: baseValues,
        override?.offset ?: baseOffset(j),
        override?.count ?: baseCount(j),
    )

    fun columnCount(j: Int): Int = overrides?.get(j)?.count ?: baseCount(j)

    fun entry(j: Int, row: Int): Double {
        val slice = overrides?.get(j)
        if (slice != null) return slice[row]
        val from = basePointers[j]
        val found = baseIndices.binarySearchInt(row, from, basePointers[j + 1])
        return if (found < 0) 0.0 else baseValues[found]
    }

    fun slice(j: Int): BasisSlice = overrides?.get(j)
        ?: BasisSlice(baseIndices, baseValues, basePointers[j], baseCount(j))

    operator fun set(j: Int, slice: BasisSlice) {
        val map = overrides ?: MutableIntObjectMap<BasisSlice>(4).also { overrides = it }
        map.put(j, slice)
    }

    fun orderAt(k: Int): Int = customOrder?.get(k) ?: k

    fun orderArray(): IntArray = customOrder ?: IntArray(size) { it }

    fun orderCopy(): IntArray? = customOrder?.copyOf()

    fun orderEquals(other: BasisTriangularMatrix): Boolean {
        val a = customOrder
        val b = other.customOrder
        if (a === b) return true
        if (a == null || b == null) return false
        return a.contentEquals(b)
    }

    fun setOrder(next: IntArray) {
        customOrder = next
    }

    // Mutates the owned permutation in place once initialized; forks receive an independent copy via [orderCopy].
    fun moveOrderToLastInPlace(position: Int, pivot: Int): IntArray {
        val order = customOrder ?: IntArray(size) { it }.also { customOrder = it }
        if (position + 1 < size) order.copyInto(order, position, position + 1, size)
        order[size - 1] = pivot
        return order
    }

    fun shareOrderFrom(other: BasisTriangularMatrix) {
        customOrder = other.customOrder
    }

    fun fork(cancelled: () -> Boolean, copiedOrder: IntArray?): BasisTriangularMatrix? {
        val source = overrides
        var copiedOverrides: MutableIntObjectMap<BasisSlice>? = null
        if (source != null && !source.isEmpty()) {
            val target = MutableIntObjectMap<BasisSlice>(source.size)
            var seen = 0
            var stopped = false
            source.forEach { key, value ->
                if (!stopped) {
                    if (seen++ % 128 == 0 && cancelled()) stopped = true else target.put(key, value)
                }
            }
            if (stopped) return null
            copiedOverrides = target
        }
        return BasisTriangularMatrix(size, basePointers, baseIndices, baseValues, copiedOverrides, copiedOrder)
    }
}
