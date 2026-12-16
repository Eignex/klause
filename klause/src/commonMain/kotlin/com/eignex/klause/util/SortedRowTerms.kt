package com.eignex.klause.util

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap

internal inline fun <reified T> sortedRowTerms(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean,
): Pair<IntArray, Array<T>> {
    val columns = sortedNonzeroRowColumns(coefficients, isZero)
    return columns to Array(columns.size) { coefficients.getValue(columns[it]) }
}

internal fun sortedRowColumns(coefficients: Map<Int, *>): IntArray =
    coefficients.keys.toIntArray().apply { sort() }

// Map keys in traversal order so a caller can assign first-seen columns before sorting.
internal inline fun <K> sortedRowColumns(
    coefficients: Map<K, *>,
    columnOf: (K) -> Int,
): IntArray {
    val columns = IntArray(coefficients.size)
    var index = 0
    for (entry in coefficients.entries) columns[index++] = columnOf(entry.key)
    columns.sort()
    return columns
}

internal inline fun <T> sortedNonzeroRowColumns(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean,
): IntArray {
    val columns = IntArrayList()
    for ((column, coefficient) in coefficients) {
        if (!isZero(coefficient)) columns.add(column)
    }
    return columns.toIntArray().apply { sort() }
}

internal fun sortedRowTerms(coefficients: MutableIntLongMap): Pair<IntArray, LongArray> {
    val nonzero = IntArrayList()
    coefficients.forEach { column, coefficient ->
        if (coefficient != 0L) nonzero.add(column)
    }
    val columns = nonzero.toIntArray().apply { sort() }
    return columns to LongArray(columns.size) { coefficients.getOrDefault(columns[it], 0L) }
}
