package com.eignex.klause.util

import com.eignex.util.collections.IntArrayList

internal inline fun <reified T> sortedRowTerms(
    coefficients: Map<Int, T>,
    noinline isZero: (T) -> Boolean,
): Pair<IntArray, Array<T>> {
    val columns = sortedNonzeroColumns(coefficients, isZero)
    return columns to Array(columns.size) { coefficients.getValue(columns[it]) }
}

private fun <T> sortedNonzeroColumns(coefficients: Map<Int, T>, isZero: (T) -> Boolean): IntArray {
    val columns = IntArrayList()
    for ((column, coefficient) in coefficients) {
        if (!isZero(coefficient)) columns.add(column)
    }
    return columns.toIntArray().apply { sort() }
}
