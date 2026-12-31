package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
inline fun <reified T> sortedRowTerms(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean,
): Pair<IntArray, Array<T>> {
    val columns = sortedNonzeroRowColumns(coefficients, isZero)
    return columns to Array(columns.size) { coefficients.getValue(columns[it]) }
}

@InternalKlauseApi
fun sortedRowColumns(coefficients: Map<Int, *>): IntArray =
    coefficients.keys.toIntArray().apply { sort() }

// Map keys in traversal order so a caller can assign first-seen columns before sorting.
@InternalKlauseApi
inline fun <K> sortedRowColumns(
    coefficients: Map<K, *>,
    columnOf: (K) -> Int,
): IntArray {
    val columns = IntArray(coefficients.size)
    var index = 0
    for (entry in coefficients.entries) columns[index++] = columnOf(entry.key)
    columns.sort()
    return columns
}

@InternalKlauseApi
inline fun <T> sortedNonzeroRowColumns(
    coefficients: Map<Int, T>,
    isZero: (T) -> Boolean,
): IntArray {
    val columns = IntArrayList()
    for ((column, coefficient) in coefficients) {
        if (!isZero(coefficient)) columns.add(column)
    }
    return columns.toIntArray().apply { sort() }
}

@InternalKlauseApi
inline fun <T> sortedNonzeroRowColumns(
    coefficients: MutableIntObjectMap<T>,
    isZero: (T) -> Boolean,
): IntArray {
    val columns = IntArrayList(coefficients.size)
    coefficients.forEach { column, coefficient ->
        if (!isZero(coefficient)) columns.add(column)
    }
    return columns.toIntArray().apply { sort() }
}

@InternalKlauseApi
fun sortedRowTerms(coefficients: MutableIntLongMap): Pair<IntArray, LongArray> {
    val nonzero = IntArrayList()
    coefficients.forEach { column, coefficient ->
        if (coefficient != 0L) nonzero.add(column)
    }
    val columns = nonzero.toIntArray().apply { sort() }
    return columns to LongArray(columns.size) { coefficients.getOrDefault(columns[it], 0L) }
}

// A column whose coefficients cancel leaves the map.
@InternalKlauseApi
fun MutableIntObjectMap<BigFraction>.addTerm(column: Int, coefficient: BigFraction) {
    val sum = get(column)?.plus(coefficient) ?: coefficient
    if (sum.isZero) remove(column) else put(column, sum)
}

// Null when the columns already ascend strictly.
@InternalKlauseApi
fun columnOrder(columns: IntArray): IntArray? {
    for (index in 1 until columns.size) {
        if (columns[index - 1] >= columns[index]) return argsortByIntKey(columns.size) { columns[it] }
    }
    return null
}

// Writes each distinct column with a nonzero total to `out`, ascending, and returns how many there are. Entries are
// read in `order`, or as they stand when it is null: `place` starts slot `to` from entry `from` and `add` sums a
// repeat of the same column into it.
@InternalKlauseApi
inline fun mergeColumns(
    columns: IntArray,
    order: IntArray?,
    out: IntArray,
    place: (to: Int, from: Int) -> Unit,
    add: (to: Int, from: Int) -> Unit,
    isZero: (slot: Int) -> Boolean,
): Int {
    var size = 0
    var position = 0
    while (position < columns.size) {
        val first = if (order == null) position else order[position]
        val column = columns[first]
        place(size, first)
        position++
        while (order != null && position < order.size && columns[order[position]] == column) {
            add(size, order[position])
            position++
        }
        if (!isZero(size)) out[size++] = column
    }
    return size
}
