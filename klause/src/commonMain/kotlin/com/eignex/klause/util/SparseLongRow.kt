package com.eignex.klause.util

import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.addExact

// Column ids belong to the caller's coordinate space. The row owns its sorted nonzero terms.
internal class SparseLongRow private constructor(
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
            if (columns.isEmpty()) return SparseLongRow(emptyIntArray(), emptyLongArray(), lower, upper)

            var ordered = true
            var nonzeroCount = 0
            for (index in columns.indices) {
                if (coefficients[index] != 0L) nonzeroCount++
                if (index > 0 && columns[index - 1] >= columns[index]) ordered = false
            }
            if (ordered) {
                if (nonzeroCount == columns.size) {
                    val outCols = if (takeInput) columns else columns.copyOf()
                    val outVals = if (takeInput) coefficients else coefficients.copyOf()
                    return SparseLongRow(outCols, outVals, lower, upper)
                }
                if (nonzeroCount == 0) return SparseLongRow(emptyIntArray(), emptyLongArray(), lower, upper)
                val outCols = IntArray(nonzeroCount)
                val outVals = LongArray(nonzeroCount)
                var write = 0
                for (index in columns.indices) {
                    val coefficient = coefficients[index]
                    if (coefficient != 0L) {
                        outCols[write] = columns[index]
                        outVals[write] = coefficient
                        write++
                    }
                }
                return SparseLongRow(outCols, outVals, lower, upper)
            }

            val order = argsortByIntKey(columns.size) { columns[it] }
            val outCols = IntArray(columns.size)
            val outVals = LongArray(columns.size)
            var outSize = 0
            var start = 0
            while (start < order.size) {
                val column = columns[order[start]]
                var sum = coefficients[order[start]]
                var end = start + 1
                while (end < order.size && columns[order[end]] == column) {
                    sum = addExact(sum, coefficients[order[end]])
                    end++
                }
                if (sum != 0L) {
                    outCols[outSize] = column
                    outVals[outSize] = sum
                    outSize++
                }
                start = end
            }
            if (outSize == 0) return SparseLongRow(emptyIntArray(), emptyLongArray(), lower, upper)
            return SparseLongRow(
                if (outSize == outCols.size) outCols else outCols.copyOf(outSize),
                if (outSize == outVals.size) outVals else outVals.copyOf(outSize),
                lower,
                upper,
            )
        }
    }
}
