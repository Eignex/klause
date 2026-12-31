package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.addExact

// Column ids belong to the caller's coordinate space. The row owns its sorted nonzero terms.
@InternalKlauseApi
class SparseLongRow private constructor(
    private val columns: IntArray,
    private val coefficients: LongArray,
    val lower: Long?,
    val upper: Long?,
) {
    val size: Int get() = columns.size

    fun columnAt(index: Int): Int = columns[index]

    fun coefficientAt(index: Int): Long = coefficients[index]

    fun copyColumns(): IntArray = columns.copyOf()

    fun copyCoefficients(): LongArray = coefficients.copyOf()

    fun remappedTerms(remap: (Int) -> Int): SparseLongRow {
        var mapped: IntArray? = null
        for (index in columns.indices) {
            val column = remap(columns[index])
            if (column != columns[index]) {
                val changed = mapped ?: columns.copyOf().also { mapped = it }
                changed[index] = column
            }
        }
        val nextColumns = mapped ?: return this
        return canonicalize(nextColumns, coefficients, lower, upper, takeInput = true)
    }

    private val hash = (((columns.contentHashCode() * 31 + coefficients.contentHashCode()) * 31 +
        lower.hashCode()) * 31 + upper.hashCode())

    override fun equals(other: Any?): Boolean = this === other ||
        (other is SparseLongRow && hash == other.hash && lower == other.lower && upper == other.upper &&
            columns.contentEquals(other.columns) && coefficients.contentEquals(other.coefficients))

    override fun hashCode(): Int = hash

    @InternalKlauseApi
    companion object {
        // The caller transfers ownership of arrays already sorted by distinct column, with no zero terms.
        fun takeSorted(
            columns: IntArray,
            coefficients: LongArray,
            lower: Long? = null,
            upper: Long? = null,
        ): SparseLongRow {
            require(columns.size == coefficients.size)
            return SparseLongRow(columns, coefficients, lower, upper)
        }

        fun snapshot(
            columns: IntArray,
            coefficients: LongArray,
            lower: Long? = null,
            upper: Long? = null,
        ): SparseLongRow = canonicalize(columns, coefficients, lower, upper, takeInput = false)

        // The caller transfers ownership of arrays that may be unsorted, repeated or contain zeros.
        fun take(
            columns: IntArray,
            coefficients: LongArray,
            lower: Long? = null,
            upper: Long? = null,
        ): SparseLongRow = canonicalize(columns, coefficients, lower, upper, takeInput = true)

        fun of(coefficients: MutableIntLongMap, lower: Long? = null, upper: Long? = null): SparseLongRow {
            val (columns, values) = sortedRowTerms(coefficients)
            return takeSorted(columns, values, lower, upper)
        }

        private fun canonicalize(
            columns: IntArray,
            coefficients: LongArray,
            lower: Long?,
            upper: Long?,
            takeInput: Boolean,
        ): SparseLongRow {
            require(columns.size == coefficients.size)
            val order = columnOrder(columns)
            if (takeInput && order == null && coefficients.none { it == 0L }) {
                return SparseLongRow(columns, coefficients, lower, upper)
            }
            val outCols = IntArray(columns.size)
            val outVals = LongArray(columns.size)
            val size = mergeColumns(
                columns,
                order,
                outCols,
                place = { to, from -> outVals[to] = coefficients[from] },
                add = { to, from -> outVals[to] = addExact(outVals[to], coefficients[from]) },
                isZero = { outVals[it] == 0L },
            )
            return SparseLongRow(
                if (size == outCols.size) outCols else outCols.copyOf(size),
                if (size == outVals.size) outVals else outVals.copyOf(size),
                lower,
                upper,
            )
        }
    }
}
