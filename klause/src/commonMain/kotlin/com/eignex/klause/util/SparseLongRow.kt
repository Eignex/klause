package com.eignex.klause.util

import com.eignex.util.collections.MutableIntLongMap

// Column ids belong to the caller's coordinate space. The row owns its sorted nonzero terms.
internal class SparseLongRow private constructor(
    private val columns: IntArray,
    private val coefficients: LongArray,
    val lower: Long?,
    val upper: Long?,
) {
    private val hash = (((columns.contentHashCode() * 31 + coefficients.contentHashCode()) * 31 +
        lower.hashCode()) * 31 + upper.hashCode())

    val size: Int get() = columns.size

    fun columnAt(index: Int): Int = columns[index]

    fun coefficientAt(index: Int): Long = coefficients[index]

    override fun equals(other: Any?): Boolean = this === other ||
        (other is SparseLongRow && hash == other.hash && lower == other.lower && upper == other.upper &&
            columns.contentEquals(other.columns) && coefficients.contentEquals(other.coefficients))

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
