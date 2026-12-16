package com.eignex.klause.propagation

import com.eignex.util.arrays.emptyIntArray

internal class PreparedBoolOccurrences(private val variables: Int) {
    private val singletons = IntArray(variables) { EMPTY }
    private val multiple = Rows(variables)
    private val filtered = Rows(variables)

    fun reserve(variable: Int, count: Int, unwatchedCount: Int) {
        if (count > 1) {
            singletons[variable] = MULTIPLE
            multiple[variable] = IntArray(count)
        }
        if (count != unwatchedCount) {
            filtered[variable] = if (unwatchedCount == 0) emptyIntArray() else IntArray(unwatchedCount)
        }
    }

    fun write(variable: Int, position: Int, factor: Int) {
        if (singletons[variable] == MULTIPLE) {
            checkNotNull(multiple[variable])[position] = factor
        } else {
            singletons[variable] = factor
        }
    }

    fun filteredRow(variable: Int): IntArray? = filtered[variable]

    fun size(variable: Int): Int = when (singletons[variable]) {
        EMPTY -> 0
        MULTIPLE -> checkNotNull(multiple[variable]).size
        else -> 1
    }

    fun factorAt(variable: Int, position: Int): Int {
        val singleton = singletons[variable]
        return if (singleton == MULTIPLE) checkNotNull(multiple[variable])[position] else singleton
    }

    fun rows(): Array<IntArray> = Array(variables) { variable ->
        when (val singleton = singletons[variable]) {
            EMPTY -> emptyIntArray()
            MULTIPLE -> checkNotNull(multiple[variable])
            else -> intArrayOf(singleton)
        }
    }

    fun wakeRows(full: Array<IntArray>): Array<IntArray> =
        if (filtered.isEmpty) full else Array(variables) { variable -> filtered[variable] ?: full[variable] }

    private class Rows(private val variables: Int) {
        private var pages: Array<Array<IntArray?>?>? = null

        val isEmpty: Boolean get() = pages == null

        operator fun get(variable: Int): IntArray? =
            pages?.get(variable shr PAGE_SHIFT)?.get(variable and PAGE_MASK)

        operator fun set(variable: Int, row: IntArray) {
            val directory = pages ?: arrayOfNulls<Array<IntArray?>>(
                ((variables.toLong() + PAGE_MASK) shr PAGE_SHIFT).toInt(),
            ).also { pages = it }
            val pageIndex = variable shr PAGE_SHIFT
            val page = directory[pageIndex] ?: arrayOfNulls<IntArray>(
                minOf(PAGE_SIZE, variables - (pageIndex shl PAGE_SHIFT)),
            ).also { directory[pageIndex] = it }
            page[variable and PAGE_MASK] = row
        }
    }

    private companion object {
        const val EMPTY = -1
        const val MULTIPLE = -2
        const val PAGE_SHIFT = 10
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
