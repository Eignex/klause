package com.eignex.klause.simplex.basis

import com.eignex.klause.util.SparseSlices
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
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
        val cursor = reachWorkspace.cursor
        matrix.forEachEntry(j, cursor[depth]) { i, value ->
            cursor[depth]++
            reachEntries++
            if (i != j && value != 0.0 && !reachWorkspace.seen[i]) return i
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
        val override = matrix.readOverride(j)
        if (override != null && override !is BasisSlice) {
            val value = if (unitDiagonal) rhs else rhs / override.entry(j)
            val products = override.scatterInto(work, -value, j)
            work.set(j, value)
            return products.toLong()
        }
        return eliminateFlat(j, rhs, override as BasisSlice?, work)
    }

    private fun eliminateFlat(j: Int, rhs: Double, slice: BasisSlice?, work: BasisWorkspace): Long {
        val colIndices = slice?.indices ?: matrix.baseIndices
        val colValues = slice?.values ?: matrix.baseValues
        val colOffset = slice?.offset ?: matrix.baseOffset(j)
        val colCount = slice?.count ?: matrix.baseCount(j)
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

internal sealed class BasisColumn(val count: Int, val height: Int, val lastIndex: Int)

internal class BasisSlice(
    val indices: IntArray,
    val values: DoubleArray,
    val offset: Int = 0,
    count: Int = indices.size,
) : BasisColumn(count, 0, if (count == 0) -1 else indices[offset + count - 1])

// Both children are nonempty. Subtree sizes let a suspended reach resume at its next entry.
internal class JoinedBasisColumn(val left: BasisColumn, val right: BasisColumn) :
    BasisColumn(left.count + right.count, 1 + maxOf(left.height, right.height), right.lastIndex)

internal class BasisCoefficient(index: Int, val value: Double) : BasisColumn(1, 0, index) {
    val index: Int get() = lastIndex
}

// Direct tests avoid a generated JVM type switch on every visited node during triangular solves.
internal fun BasisColumn.entry(index: Int): Double {
    var part = this
    while (part is JoinedBasisColumn) part = if (index <= part.left.lastIndex) part.left else part.right
    if (part is BasisCoefficient) return if (index == part.index) part.value else 0.0
    part as BasisSlice
    val found = part.indices.binarySearchInt(index, part.offset, part.offset + part.count)
    return if (found < 0) 0.0 else part.values[found]
}

internal fun BasisColumn.scatterInto(work: BasisWorkspace, scale: Double, skip: Int = -1): Int {
    if (this is JoinedBasisColumn) return left.scatterInto(work, scale, skip) + right.scatterInto(work, scale, skip)
    if (this is BasisSlice) return scatterSlice(work, scale, skip)
    this as BasisCoefficient
    if (index != skip) work.set(index, work.values[index] + scale * value)
    return if (index == skip) 0 else 1
}

private fun BasisSlice.scatterSlice(work: BasisWorkspace, scale: Double, skip: Int): Int {
    val found = if (count > 0 && skip in indices[offset]..lastIndex) {
        indices.binarySearchInt(skip, offset, offset + count)
    } else {
        -1
    }
    if (found < 0) {
        work.scatterUnchecked(scale, indices, values, offset, count)
        return count
    }
    work.scatterUnchecked(scale, indices, values, offset, found - offset)
    work.scatterUnchecked(scale, indices, values, found + 1, offset + count - found - 1)
    return count - 1
}

internal inline fun BasisColumn.forEachEntry(start: Int, read: (Int, Double) -> Unit) {
    var position = start
    while (position < count) {
        var part = this
        var skip = position
        while (part is JoinedBasisColumn) {
            if (skip < part.left.count) {
                part = part.left
            } else {
                skip -= part.left.count
                part = part.right
            }
        }
        if (part is BasisCoefficient) {
            read(part.index, part.value)
        } else {
            part as BasisSlice
            for (k in part.offset + skip until part.offset + part.count) read(part.indices[k], part.values[k])
        }
        position += part.count - skip
    }
}

private const val PAGE_SIZE = 1 shl BASIS_OVERRIDE_PAGE_SHIFT
private const val PAGE_MASK = PAGE_SIZE - 1

private class BasisOverrides(private val size: Int) {
    private val pages =
        arrayOfNulls<Array<BasisColumn?>>(((size.toLong() + PAGE_MASK) ushr BASIS_OVERRIDE_PAGE_SHIFT).toInt())
    private val edited = IntArrayList()

    operator fun get(j: Int): BasisColumn? = pages[j ushr BASIS_OVERRIDE_PAGE_SHIFT]?.get(j and PAGE_MASK)

    operator fun set(j: Int, slice: BasisColumn) {
        val index = j ushr BASIS_OVERRIDE_PAGE_SHIFT
        val page = pages[index] ?: arrayOfNulls<BasisColumn>(PAGE_SIZE).also { pages[index] = it }
        val slot = j and PAGE_MASK
        if (page[slot] == null) edited.add(j)
        page[slot] = slice
    }

    fun fork(cancelled: () -> Boolean): BasisOverrides? {
        val copy = BasisOverrides(size)
        for (i in 0 until edited.size) {
            if (i % 128 == 0 && cancelled()) return null
            val j = edited[i]
            copy[j] = checkNotNull(get(j))
        }
        return copy
    }
}

// Reads immutable base CSC directly and allocates column overrides and custom orders only on Forrest-Tomlin edits.
internal class BasisTriangularMatrix private constructor(
    val size: Int,
    private val basePointers: IntArray,
    val baseIndices: IntArray,
    val baseValues: DoubleArray,
    private var overrides: BasisOverrides?,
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

    fun overrideOrNull(j: Int): BasisColumn? = overrides?.get(j)
    var segmentTraversals = 0L
        private set

    fun readOverride(j: Int): BasisColumn? {
        val column = overrideOrNull(j)
        if (column is JoinedBasisColumn) segmentTraversals++
        return column
    }

    fun baseOffset(j: Int): Int = basePointers[j]
    fun baseCount(j: Int): Int = basePointers[j + 1] - basePointers[j]

    inline fun forEachEntry(j: Int, start: Int = 0, read: (Int, Double) -> Unit) {
        val column = readOverride(j)
        if (column == null) {
            for (k in baseOffset(j) + start until baseOffset(j + 1)) read(baseIndices[k], baseValues[k])
        } else {
            column.forEachEntry(start, read)
        }
    }

    fun columnCount(j: Int): Int = overrides?.get(j)?.count ?: baseCount(j)

    fun entry(j: Int, row: Int): Double {
        overrideOrNull(j)?.let { return it.entry(row) }
        val found = baseIndices.binarySearchInt(row, baseOffset(j), baseOffset(j + 1))
        return if (found < 0) 0.0 else baseValues[found]
    }

    operator fun set(j: Int, slice: BasisColumn) {
        val edits = overrides ?: BasisOverrides(size).also { overrides = it }
        edits[j] = slice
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
        val copiedOverrides = if (source == null) null else source.fork(cancelled) ?: return null
        return BasisTriangularMatrix(size, basePointers, baseIndices, baseValues, copiedOverrides, copiedOrder)
    }
}
