package com.eignex.klause.util

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap

internal inline fun <reified T> sortedRowTerms(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean,
): Pair<IntArray, Array<T>> {
    val columns = sortedRowColumns(coefficients, isZero)
    return columns to Array(columns.size) { coefficients.getValue(columns[it]) }
}

internal inline fun <T> sortedRowColumns(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean = { false },
): IntArray = sortedRowColumns(coefficients, isZero) { it }

// Map keys in traversal order so a caller can assign first-seen columns before sorting.
internal inline fun <K, T> sortedRowColumns(
    coefficients: Map<K, T>,
    isZero: (T) -> Boolean = { false },
    columnOf: (K) -> Int,
): IntArray {
    val columns = IntArray(coefficients.size)
    var size = 0
    for ((key, coefficient) in coefficients) {
        if (!isZero(coefficient)) columns[size++] = columnOf(key)
    }
    columns.sort(0, size)
    return if (size == columns.size) columns else columns.copyOf(size)
}

internal fun sortedRowTerms(coefficients: MutableIntLongMap): Pair<IntArray, LongArray> {
    val nonzero = IntArrayList()
    coefficients.forEach { column, coefficient ->
        if (coefficient != 0L) nonzero.add(column)
    }
    val columns = nonzero.toIntArray().apply { sort() }
    return columns to LongArray(columns.size) { coefficients.getOrDefault(columns[it], 0L) }
}
