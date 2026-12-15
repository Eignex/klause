package com.eignex.klause.util

import com.eignex.util.collections.MutableIntLongMap

// Column ids belong to the caller's coordinate space.
internal sealed class LongRowTerms(
    private val columns: IntArray,
    private val coefficients: LongArray,
) {
    val size: Int get() = columns.size

    fun columnAt(index: Int): Int = columns[index]

    fun coefficientAt(index: Int): Long = coefficients[index]

    fun copyColumns(): IntArray = columns.copyOf()

    fun copyCoefficients(): LongArray = coefficients.copyOf()

    fun remappedTerms(remap: (Int) -> Int): LongRowTerms {
        var mapped: IntArray? = null
        for (index in columns.indices) {
            val column = remap(columns[index])
            if (column != columns[index]) {
                val changed = mapped ?: columns.copyOf().also { mapped = it }
                changed[index] = column
            }
        }
        return mapped?.let { take(it, coefficients) } ?: this
    }

    protected fun termHashCode(): Int = columns.contentHashCode() * 31 + coefficients.contentHashCode()

    protected fun termsEqual(other: LongRowTerms): Boolean =
        columns.contentEquals(other.columns) && coefficients.contentEquals(other.coefficients)

    private class Authored(columns: IntArray, coefficients: LongArray) : LongRowTerms(columns, coefficients)

    companion object {
        fun snapshot(columns: IntArray, coefficients: LongArray): LongRowTerms =
            take(columns.copyOf(), coefficients.copyOf())

        // The caller transfers ownership without coalescing, dropping terms or changing their order.
        fun take(columns: IntArray, coefficients: LongArray): LongRowTerms {
            require(columns.size == coefficients.size)
            for (index in columns.indices) {
                if (coefficients[index] == 0L || (index > 0 && columns[index - 1] >= columns[index])) {
                    return Authored(columns, coefficients)
                }
            }
            return SparseLongRow.takeSorted(columns, coefficients)
        }
    }
}

// The row owns its sorted nonzero terms.
internal class SparseLongRow private constructor(
    columns: IntArray,
    coefficients: LongArray,
    val lower: Long?,
    val upper: Long?,
) : LongRowTerms(columns, coefficients) {
    private val hash = (termHashCode() * 31 + lower.hashCode()) * 31 + upper.hashCode()

    override fun equals(other: Any?): Boolean = this === other ||
        (other is SparseLongRow && hash == other.hash && lower == other.lower && upper == other.upper &&
            termsEqual(other))

    override fun hashCode(): Int = hash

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

        fun of(coefficients: MutableIntLongMap, lower: Long? = null, upper: Long? = null): SparseLongRow {
            val (columns, values) = sortedRowTerms(coefficients)
            return takeSorted(columns, values, lower, upper)
        }
    }
}
