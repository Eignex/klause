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
                matrix.forEachInOrder(ascending = lower) { j ->
                    visits++
                    arithmetic += eliminate(j, work)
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

    private fun eliminate(j: Int, work: BasisWorkspace): Long {
        val rhs = work.values[j]
        if (rhs == 0.0) return 0
        return eliminateFlat(j, rhs, matrix.readOverride(j), work)
    }

    private fun eliminateFlat(j: Int, rhs: Double, slice: BasisReadBuffer?, work: BasisWorkspace): Long {
        val colIndices: IntArray
        val colValues: DoubleArray
        val colOffset: Int
        val colCount: Int
        if (slice == null) {
            colIndices = matrix.baseIndices
            colValues = matrix.baseValues
            colOffset = matrix.baseOffset(j)
            colCount = matrix.baseCount(j)
        } else {
            colIndices = slice.indices
            colValues = slice.values
            colOffset = slice.offset
            colCount = slice.count
        }
        if (colCount == 0) {
            work.set(j, if (unitDiagonal) rhs else rhs / 0.0)
            return 0
        }
        val found = slice?.diagonalIndex(j) ?: findDiagonalIndex(colIndices, colOffset, colCount, j)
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

internal sealed class BasisColumn(val count: Int, val height: Int, val lastIndex: Int)

internal class BasisSlice(
    val indices: IntArray,
    val values: DoubleArray,
    val offset: Int = 0,
    count: Int = indices.size,
) : BasisColumn(count, 0, if (count == 0) -1 else indices[offset + count - 1])

// Both children are nonempty and ordered by index.
internal class JoinedBasisColumn(val left: BasisColumn, val right: BasisColumn) :
    BasisColumn(left.count + right.count, 1 + maxOf(left.height, right.height), right.lastIndex)

internal class BasisCoefficient(index: Int, val value: Double) : BasisColumn(1, 0, index) {
    val index: Int get() = lastIndex
}

// Direct tests avoid a generated JVM type switch on every visited node.
internal fun BasisColumn.entry(index: Int): Double {
    var part = this
    while (part is JoinedBasisColumn) part = if (index <= part.left.lastIndex) part.left else part.right
    if (part is BasisCoefficient) return if (index == part.index) part.value else 0.0
    part as BasisSlice
    val found = part.indices.binarySearchInt(index, part.offset, part.offset + part.count)
    return if (found < 0) 0.0 else part.values[found]
}

private val noIndices = intArrayOf()
private val noValues = doubleArrayOf()

// Reads borrow flat slices directly. Only private arrays are refillable, and a read buffer
// is never an edit source, so forks can keep sharing the immutable tree without sharing scratch.
internal open class BasisReadBuffer {
    var indices = noIndices
        private set
    var values = noValues
        private set
    var offset = 0
        private set
    var count = 0
        private set
    private var borrowed = false
    private var diagonal = Int.MAX_VALUE

    // Negative results encode insertion positions, so only an impossible array index marks a cold lookup.
    fun diagonalIndex(j: Int): Int {
        if (diagonal == Int.MAX_VALUE) diagonal = findDiagonalIndex(indices, offset, count, j)
        return diagonal
    }

    fun invalidate(nextCount: Int) {
        diagonal = Int.MAX_VALUE
        if (borrowed || indices.size > nextCount.toLong() * BASIS_READ_BUFFER_GROWTH_FACTOR) {
            indices = noIndices
            values = noValues
            borrowed = false
        }
    }

    fun pack(column: BasisColumn): BasisReadBuffer {
        diagonal = Int.MAX_VALUE
        count = column.count
        if (column is BasisSlice) {
            indices = column.indices
            values = column.values
            offset = column.offset
            borrowed = true
            return this
        }
        if (borrowed || indices.size < count) {
            val grown = if (borrowed) 0L else indices.size.toLong() * BASIS_READ_BUFFER_GROWTH_FACTOR
            indices = IntArray(maxOf(count, grown.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()))
            values = DoubleArray(indices.size)
            borrowed = false
        }
        offset = 0
        copy(column, 0)
        return this
    }

    private fun copy(column: BasisColumn, out: Int) {
        var part = column
        var position = out
        while (part is JoinedBasisColumn) {
            copy(part.left, position)
            position += part.left.count
            part = part.right
        }
        if (part is BasisSlice) {
            val end = part.offset + part.count
            part.indices.copyInto(indices, position, part.offset, end)
            part.values.copyInto(values, position, part.offset, end)
        } else {
            part as BasisCoefficient
            indices[position] = part.index
            values[position] = part.value
        }
    }
}

private const val PAGE_SIZE = 1 shl BASIS_OVERRIDE_PAGE_SHIFT
private const val PAGE_MASK = PAGE_SIZE - 1

private class BasisOverride(source: BasisColumn) : BasisReadBuffer() {
    var source = source
        private set
    var ready = false
        private set

    fun replace(column: BasisColumn) {
        source = column
        invalidate(column.count)
        ready = false
    }

    fun prepare() {
        pack(source)
        ready = true
    }
}

private class BasisOverrides(private val size: Int) {
    private val pages =
        arrayOfNulls<Array<BasisOverride?>>(((size.toLong() + PAGE_MASK) ushr BASIS_OVERRIDE_PAGE_SHIFT).toInt())
    private val edited = IntArrayList()

    operator fun get(j: Int): BasisOverride? = pages[j ushr BASIS_OVERRIDE_PAGE_SHIFT]?.get(j and PAGE_MASK)

    operator fun set(j: Int, slice: BasisColumn) {
        val index = j ushr BASIS_OVERRIDE_PAGE_SHIFT
        val page = pages[index] ?: arrayOfNulls<BasisOverride>(PAGE_SIZE).also { pages[index] = it }
        val slot = j and PAGE_MASK
        val entry = page[slot]
        if (entry == null) {
            edited.add(j)
            page[slot] = BasisOverride(slice)
        } else {
            entry.replace(slice)
        }
    }

    fun fork(cancelled: () -> Boolean): BasisOverrides? {
        val copy = BasisOverrides(size)
        for (i in 0 until edited.size) {
            if (i % 128 == 0 && cancelled()) return null
            val j = edited[i]
            copy[j] = checkNotNull(get(j)).source
        }
        return copy
    }
}

private const val ORDER_LINK_NONE = 1
private const val ORDER_LINK_OFFSET = 2

// Doubly-linked triangular pivot order with monotonic ranks. Zero entries mean untouched identity links/ranks,
// avoiding an O(n) initialization pass and keeping each move-to-last relink O(1).
internal class BasisOrder private constructor(
    val size: Int,
    private val prev: IntArray,
    private val next: IntArray,
    private val rank: IntArray,
    head: Int,
    tail: Int,
    private var nextRank: Int,
) {
    constructor(size: Int, initialNextRank: Int = size) : this(
        size = size,
        prev = IntArray(size),
        next = IntArray(size),
        rank = IntArray(size),
        head = if (size == 0) -1 else 0,
        tail = size - 1,
        nextRank = initialNextRank,
    ) {
        require(size >= 0 && initialNextRank >= size)
    }

    var head: Int = head
        private set
    var tail: Int = tail
        private set

    fun prevOf(label: Int): Int {
        val encoded = prev[label]
        return if (encoded == 0) label - 1 else encoded - ORDER_LINK_OFFSET
    }

    fun nextOf(label: Int): Int {
        val encoded = next[label]
        return if (encoded == 0) {
            if (label + 1 < size) label + 1 else -1
        } else {
            encoded - ORDER_LINK_OFFSET
        }
    }

    fun rankOf(label: Int): Int {
        val encoded = rank[label]
        return if (encoded == 0) label else encoded - 1
    }

    fun moveToLast(pivot: Int): Long {
        require(pivot in 0 until size)
        if (pivot == tail) return 0L
        val before = prevOf(pivot)
        val after = nextOf(pivot)
        if (before >= 0) {
            next[before] = after + ORDER_LINK_OFFSET
        } else {
            head = after
        }
        prev[after] = before + ORDER_LINK_OFFSET
        next[tail] = pivot + ORDER_LINK_OFFSET
        prev[pivot] = tail + ORDER_LINK_OFFSET
        next[pivot] = ORDER_LINK_NONE
        tail = pivot
        return if (nextRank == Int.MAX_VALUE) {
            1L + renumber()
        } else {
            rank[pivot] = nextRank + 1
            nextRank++
            1L
        }
    }

    private fun renumber(): Long {
        var pos = 0
        var node = head
        while (node >= 0) {
            rank[node] = pos + 1
            pos++
            node = nextOf(node)
        }
        nextRank = pos
        return pos.toLong()
    }

    fun copy(): BasisOrder = BasisOrder(
        size = size,
        prev = prev.copyOf(),
        next = next.copyOf(),
        rank = rank.copyOf(),
        head = head,
        tail = tail,
        nextRank = nextRank,
    )

    fun toIntArray(): IntArray {
        val result = IntArray(size)
        var out = 0
        var node = head
        while (node >= 0) {
            result[out++] = node
            node = nextOf(node)
        }
        return result
    }

    fun contentEquals(other: BasisOrder): Boolean {
        if (this === other) return true
        if (size != other.size || head != other.head || tail != other.tail) return false
        var left = head
        var right = other.head
        while (left >= 0 && left == right) {
            left = nextOf(left)
            right = other.nextOf(right)
        }
        return left < 0 && right < 0
    }
}

// Reads immutable base CSC directly and allocates column overrides and custom orders only on Forrest-Tomlin edits.
internal class BasisTriangularMatrix private constructor(
    val size: Int,
    private val basePointers: IntArray,
    val baseIndices: IntArray,
    val baseValues: DoubleArray,
    private var overrides: BasisOverrides?,
    customOrder: BasisOrder?,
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

    var customOrder: BasisOrder? = customOrder
        private set

    var segmentTraversals = 0L
        private set

    fun overrideOrNull(j: Int): BasisColumn? = overrides?.get(j)?.source

    fun readOverride(j: Int): BasisReadBuffer? {
        val edit = overrides?.get(j) ?: return null
        if (!edit.ready) {
            if (edit.source is JoinedBasisColumn) segmentTraversals++
            edit.prepare()
        }
        return edit
    }

    fun baseOffset(j: Int): Int = basePointers[j]
    fun baseCount(j: Int): Int = basePointers[j + 1] - basePointers[j]

    inline fun forEachEntry(j: Int, start: Int = 0, read: (Int, Double) -> Unit) {
        val column = readOverride(j)
        if (column == null) {
            for (k in baseOffset(j) + start until baseOffset(j + 1)) read(baseIndices[k], baseValues[k])
        } else {
            val indices = column.indices
            val values = column.values
            val offset = column.offset
            for (k in offset + start until offset + column.count) read(indices[k], values[k])
        }
    }

    fun columnCount(j: Int): Int = overrideOrNull(j)?.count ?: baseCount(j)

    fun entry(j: Int, row: Int): Double {
        overrideOrNull(j)?.let { return it.entry(row) }
        val found = baseIndices.binarySearchInt(row, baseOffset(j), baseOffset(j + 1))
        return if (found < 0) 0.0 else baseValues[found]
    }

    operator fun set(j: Int, slice: BasisColumn) {
        val edits = overrides ?: BasisOverrides(size).also { overrides = it }
        edits[j] = slice
    }

    fun rankOf(label: Int): Int = customOrder?.rankOf(label) ?: label

    inline fun forEachInOrder(ascending: Boolean, visit: (Int) -> Unit) {
        val order = customOrder
        if (order == null) {
            if (ascending) {
                for (j in 0 until size) visit(j)
            } else {
                for (j in size - 1 downTo 0) visit(j)
            }
        } else if (ascending) {
            var j = order.head
            while (j >= 0) {
                visit(j)
                j = order.nextOf(j)
            }
        } else {
            var j = order.tail
            while (j >= 0) {
                visit(j)
                j = order.prevOf(j)
            }
        }
    }

    fun orderArray(): IntArray = customOrder?.toIntArray() ?: IntArray(size) { it }

    fun orderCopy(): BasisOrder? = customOrder?.copy()

    fun orderEquals(other: BasisTriangularMatrix): Boolean {
        val a = customOrder
        val b = other.customOrder
        if (a === b) return true
        if (a == null || b == null) return false
        return a.contentEquals(b)
    }

    // Mutates the owned permutation in place once initialized; forks receive an independent copy via [orderCopy].
    fun moveOrderToLastInPlace(pivot: Int): Long {
        require(pivot in 0 until size)
        var order = customOrder
        if (order == null) {
            if (pivot == size - 1) return 0L
            order = BasisOrder(size)
            customOrder = order
        }
        return order.moveToLast(pivot)
    }

    fun shareOrderFrom(other: BasisTriangularMatrix) {
        customOrder = other.customOrder
    }

    fun fork(cancelled: () -> Boolean, copiedOrder: BasisOrder?): BasisTriangularMatrix? {
        val source = overrides
        val copiedOverrides = if (source == null) null else source.fork(cancelled) ?: return null
        return BasisTriangularMatrix(size, basePointers, baseIndices, baseValues, copiedOverrides, copiedOrder)
    }
}
