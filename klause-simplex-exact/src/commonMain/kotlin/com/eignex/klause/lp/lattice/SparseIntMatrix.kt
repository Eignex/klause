package com.eignex.klause.lp.lattice

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.sortedRowTerms
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.toSortedIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.negate
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// `index` is strictly ascending, `value` is index-aligned, and no stored value is zero.
// Matrix kernels consume coefficients. Callers keep the relation's optional interval when attaching its sides.
@InternalKlauseApi
class SparseIntRow(
    val index: IntArray,
    val value: Array<BigInt>,
    val lower: BigInt?,
    val upper: BigInt?,
) {
    constructor(index: IntArray, value: Array<BigInt>) : this(index, value, null, null)

    init {
        require(index.size == value.size)
    }

    fun withInterval(lower: BigInt?, upper: BigInt?): SparseIntRow =
        if (lower === this.lower && upper === this.upper) this else SparseIntRow(index, value, lower, upper)

    // `Int.MAX_VALUE` when the row is zero.
    val lead: Int get() = if (index.isEmpty()) Int.MAX_VALUE else index[0]

    // The pivot in a lower-triangular form; -1 when zero.
    val trail: Int get() = if (index.isEmpty()) -1 else index[index.size - 1]

    val isZero: Boolean get() = index.isEmpty()

    operator fun get(column: Int): BigInt {
        val position = index.binarySearchInt(column)
        return if (position >= 0) value[position] else BIG_ZERO
    }

    @InternalKlauseApi
    companion object {
        val Zero = SparseIntRow(IntArray(0), emptyArray())
    }
}

@InternalKlauseApi
fun sparseIntRow(entries: Map<Int, BigInt>): SparseIntRow = sparseIntRow(entries, null, null)

@InternalKlauseApi
fun sparseIntRow(
    entries: Map<Int, BigInt>,
    lower: BigInt?,
    upper: BigInt?,
): SparseIntRow {
    if (entries.isEmpty()) return SparseIntRow.Zero.withInterval(lower, upper)
    val (columns, coefficients) = sortedRowTerms(entries, BigInt::isZero)
    if (columns.isEmpty()) return SparseIntRow.Zero.withInterval(lower, upper)
    return SparseIntRow(columns, coefficients, lower, upper)
}

// `V` starts as the identity and is touched only by column operations, so column-major storage makes a swap a
// pointer exchange, and an untouched column stays null until first access so only moved columns cost anything.
@InternalKlauseApi
class UnimodularTransform(val size: Int) {
    private val columns = arrayOfNulls<MutableIntObjectMap<BigInt>>(size)
    private val operations = ArrayList<UnimodularColumnOperation>()

    private fun column(j: Int): MutableIntObjectMap<BigInt> = columns[j] ?: MutableIntObjectMap<BigInt>(2)
        .also {
            it.put(j, BIG_ONE)
            columns[j] = it
        }

    operator fun get(i: Int, j: Int): BigInt = column(j)[i] ?: BIG_ZERO

    fun swap(x: Int, y: Int) {
        if (x == y) return
        val cx = column(x)
        val cy = column(y)
        columns[x] = cy
        columns[y] = cx
        operations.add(UnimodularColumnOperation.Swap(x, y))
    }

    fun negate(j: Int) {
        val c = column(j)
        for (row in c.keysToIntArray()) c.put(row, -c.getValue(row))
        operations.add(UnimodularColumnOperation.Negate(j))
    }

    fun addMultiple(target: Int, source: Int, factor: BigInt) {
        if (target == source || factor.isZero()) return
        val src = column(source)
        val dst = column(target)
        src.forEach { row, v ->
            val next = (dst[row] ?: BIG_ZERO) + factor * v
            if (next.isZero()) dst.remove(row) else dst.put(row, next)
        }
        operations.add(UnimodularColumnOperation.AddMultiple(target, source, factor))
    }

    fun inverse(): UnimodularTransform {
        val result = UnimodularTransform(size)
        for (operation in operations.asReversed()) {
            when (operation) {
                is UnimodularColumnOperation.Swap -> result.swap(operation.x, operation.y)

                is UnimodularColumnOperation.Negate -> result.negate(operation.column)

                is UnimodularColumnOperation.AddMultiple -> {
                    result.addMultiple(operation.target, operation.source, operation.factor.negate())
                }
            }
        }
        return result
    }

    // Does not materialise untouched identity columns.
    inline fun forEachEntry(action: (row: Int, col: Int, value: BigInt) -> Unit) {
        for (j in 0 until size) {
            val c = columnOrNull(j)
            if (c == null) action(j, j, BIG_ONE) else c.forEach { i, v -> action(i, j, v) }
        }
    }

    fun recover(y: Array<BigInt>): Array<BigInt> {
        val x = Array(size) { BIG_ZERO }
        forEachEntry { row, col, value -> x[row] += value * y[col] }
        return x
    }

    @PublishedApi
    internal fun columnOrNull(j: Int): MutableIntObjectMap<BigInt>? = columns[j]
}

private sealed interface UnimodularColumnOperation {
    data class Swap(val x: Int, val y: Int) : UnimodularColumnOperation

    data class Negate(val column: Int) : UnimodularColumnOperation

    data class AddMultiple(val target: Int, val source: Int, val factor: BigInt) : UnimodularColumnOperation
}

// Column and row views of the same entries: the Hermite reduction searches rows and acts by column operations, and
// either alone would make the other a full scan per step.
internal class SparseIntColumns(val rows: Int, val cols: Int, source: List<SparseIntRow>) {
    private val columns = arrayOfNulls<MutableIntObjectMap<BigInt>>(cols)

    val rowSupport = Array(rows) { IntHashSet() }

    init {
        for (i in source.indices) {
            val row = source[i]
            for (k in row.index.indices) {
                val j = row.index[k]
                if (j >= cols) continue
                cell(j).put(i, row.value[k])
                rowSupport[i].add(j)
            }
        }
    }

    private fun cell(j: Int): MutableIntObjectMap<BigInt> =
        columns[j] ?: MutableIntObjectMap<BigInt>().also { columns[j] = it }

    operator fun get(i: Int, j: Int): BigInt = columns[j]?.get(i) ?: BIG_ZERO

    fun swap(x: Int, y: Int) {
        if (x == y) return
        val cx = columns[x]
        val cy = columns[y]
        cx?.forEach { i, _ ->
            if (cy?.containsKey(i) != true) {
                rowSupport[i].remove(x)
                rowSupport[i].add(y)
            }
        }
        cy?.forEach { i, _ ->
            if (cx?.containsKey(i) != true) {
                rowSupport[i].remove(y)
                rowSupport[i].add(x)
            }
        }
        columns[x] = cy
        columns[y] = cx
    }

    fun negate(j: Int) {
        val c = columns[j] ?: return
        for (i in c.keysToIntArray()) c.put(i, -c.getValue(i))
    }

    fun addMultiple(target: Int, source: Int, factor: BigInt) {
        if (target == source || factor.isZero()) return
        val src = columns[source] ?: return
        val dst = cell(target)
        src.forEach { i, v ->
            val next = (dst[i] ?: BIG_ZERO) + factor * v
            if (next.isZero()) {
                dst.remove(i)
                rowSupport[i].remove(target)
            } else {
                dst.put(i, next)
                rowSupport[i].add(target)
            }
        }
    }

    fun toRows(): List<SparseIntRow> = List(rows) { i ->
        val cs = rowSupport[i].toSortedIntArray()
        SparseIntRow(cs, Array(cs.size) { this[i, cs[it]] })
    }
}
