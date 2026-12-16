package com.eignex.klause.lp.engine

import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList

internal class ExactLpRowTerms private constructor(
    private val columns: IntArray,
    private val coefficients: Array<ExactLpNumber>,
) {
    val size: Int get() = columns.size

    fun columnAt(index: Int): Int = columns[index]

    fun coefficientAt(index: Int): ExactLpNumber = coefficients[index]

    fun validColumns(structuralColumns: Int): Boolean {
        var previous = -1
        for (column in columns) {
            if (column <= previous || column >= structuralColumns) return false
            previous = column
        }
        return true
    }

    class Builder {
        private val columns = IntArrayList()
        private val coefficients = ArrayList<ExactLpNumber>()

        fun add(column: Int, coefficient: ExactLpNumber) {
            columns.add(column)
            coefficients.add(coefficient)
        }

        fun build(): ExactLpRowTerms = if (columns.size == 0) {
            Empty
        } else {
            ExactLpRowTerms(columns.toIntArray(), coefficients.toTypedArray())
        }

        fun buildInColumnOrder(): ExactLpRowTerms {
            val order = argsortByIntKey(columns.size) { columns[it] }
            return generate(order.size, { columns[order[it]] }) { coefficients[order[it]] }
        }
    }

    companion object {
        val Empty = ExactLpRowTerms(IntArray(0), emptyArray())

        inline fun generate(
            size: Int,
            columnAt: (Int) -> Int,
            coefficientAt: (Int) -> ExactLpNumber,
        ): ExactLpRowTerms {
            if (size == 0) return Empty
            val columns = IntArray(size)
            val coefficients = Array(size) { index ->
                columns[index] = columnAt(index)
                coefficientAt(index)
            }
            return ExactLpRowTerms(columns, coefficients)
        }

        inline fun fromColumns(columns: IntArray, coefficientAt: (Int) -> ExactLpNumber): ExactLpRowTerms =
            generate(columns.size, { columns[it] }, coefficientAt)

        // The caller transfers the array and must not write it again.
        inline fun fromOwnedColumns(columns: IntArray, coefficientAt: (Int) -> ExactLpNumber): ExactLpRowTerms =
            if (columns.isEmpty()) Empty else ExactLpRowTerms(columns, Array(columns.size) { coefficientAt(it) })
    }
}
