package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray

private const val VARIABLES_PER_PAGE = 256
private const val UINT16_MAX = 0xffff

internal class FactorOccurrences private constructor(
    private val ids: IntArray?,
    private val relativeIds: ShortArray?,
    private val base: Int,
    private val start: Int,
    private val end: Int,
) {
    constructor(ids: IntArray, start: Int = 0, end: Int = ids.size) : this(ids, null, 0, start, end)
    constructor(ids: ShortArray, base: Int, start: Int, end: Int) : this(null, ids, base, start, end)

    val size: Int get() = end - start

    fun isEmpty(): Boolean = start == end

    operator fun get(index: Int): Int {
        val absolute = start + index
        return ids?.get(absolute) ?: (base + (checkNotNull(relativeIds)[absolute].toInt() and UINT16_MAX))
    }

    operator fun iterator(): IntIterator = object : IntIterator() {
        private var next = 0
        override fun hasNext(): Boolean = next < size
        override fun nextInt(): Int = this@FactorOccurrences[next++]
    }

    inline fun forEach(action: (Int) -> Unit) {
        val absolute = ids
        if (absolute != null) {
            for (i in start until end) action(absolute[i])
        } else {
            val relative = checkNotNull(relativeIds)
            for (i in start until end) action(base + (relative[i].toInt() and UINT16_MAX))
        }
    }

    inline fun any(predicate: (Int) -> Boolean): Boolean {
        forEach { if (predicate(it)) return true }
        return false
    }

    inline fun none(predicate: (Int) -> Boolean): Boolean = !any(predicate)

    fun toIntArray(): IntArray = if (isEmpty()) emptyIntArray() else IntArray(size) { this[it] }
}

/** Factor IDs in ascending order, with one entry per distinct variable in a scored factor. */
internal class BooleanOccurrenceIndex private constructor(private val pages: Array<Page?>, size: Int) {
    val arrays: Array<IntArray> by lazy { Array(size) { this[it].toIntArray() } }

    operator fun get(variable: Int): FactorOccurrences {
        val page = pages[variable / VARIABLES_PER_PAGE] ?: return EMPTY_ROW
        return page.row(variable % VARIABLES_PER_PAGE)
    }

    // Preparation has exclusive access until the occurrence lists are filled.
    fun append(variable: Int, factor: Int) {
        val page = checkNotNull(pages[variable / VARIABLES_PER_PAGE])
        val row = variable % VARIABLES_PER_PAGE
        page.write(row, page.ends[row]++, factor)
    }

    private sealed class Page(val ends: IntArray) {
        protected fun start(row: Int): Int = if (row == 0) 0 else ends[row - 1]
        abstract fun row(row: Int): FactorOccurrences
        abstract fun write(row: Int, position: Int, factor: Int)
    }

    private class Absolute(ends: IntArray, private val ids: IntArray) : Page(ends) {
        override fun row(row: Int): FactorOccurrences = FactorOccurrences(ids, start(row), ends[row])
        override fun write(row: Int, position: Int, factor: Int) {
            ids[position] = factor
        }
    }

    // Source regions whose factor IDs are close together need only a local offset per occurrence.
    private class Relative(ends: IntArray, private val ids: ShortArray, private val base: Int) : Page(ends) {
        override fun row(row: Int): FactorOccurrences = FactorOccurrences(ids, base, start(row), ends[row])
        override fun write(row: Int, position: Int, factor: Int) {
            ids[position] = (factor - base).toShort()
        }
    }

    private class Separate(ends: IntArray, private val rows: Array<IntArray>) : Page(ends) {
        override fun row(row: Int): FactorOccurrences = FactorOccurrences(rows[row])
        override fun write(row: Int, position: Int, factor: Int) {
            rows[row][position] = factor
        }
    }

    internal class Builder(private val variableCount: Int) {
        private val counts = arrayOfNulls<Counts>(
            if (variableCount == 0) 0 else (variableCount - 1) / VARIABLES_PER_PAGE + 1,
        )

        fun count(variable: Int, factor: Int) {
            val index = variable / VARIABLES_PER_PAGE
            val page = counts[index] ?: Counts(minOf(VARIABLES_PER_PAGE, variableCount - index * VARIABLES_PER_PAGE))
                .also { counts[index] = it }
            page.rows[variable % VARIABLES_PER_PAGE]++
            page.first = minOf(page.first, factor)
            page.last = factor
        }

        suspend fun SequenceScope<LocalSearchProblem?>.allocate(): BooleanOccurrenceIndex {
            val pages = arrayOfNulls<Page>(counts.size)
            yield(null)
            for (index in counts.indices) {
                val page = counts[index]
                if (page != null) {
                    pages[index] = page.allocate()
                    counts[index] = null
                }
                yield(null)
            }
            return BooleanOccurrenceIndex(pages, variableCount)
        }

        private class Counts(size: Int) {
            val rows = IntArray(size)
            var first = Int.MAX_VALUE
            var last = 0

            fun allocate(): Page {
                val size = rows.sumOf(Int::toLong)
                if (size > Int.MAX_VALUE - 8L) {
                    // A page may contain more postings than a single array can address.
                    val separate = Array(rows.size) { row ->
                        val count = rows[row]
                        rows[row] = 0
                        if (count == 0) emptyIntArray() else IntArray(count)
                    }
                    return Separate(rows, separate)
                }
                // The same column holds counts, then write cursors, then the final row ends.
                var offset = 0
                for (v in rows.indices) {
                    val count = rows[v]
                    rows[v] = offset
                    offset += count
                }
                return if (last - first <= UINT16_MAX) {
                    Relative(rows, ShortArray(offset), first)
                } else {
                    Absolute(rows, IntArray(offset))
                }
            }
        }
    }

    private companion object {
        val EMPTY_ROW = FactorOccurrences(emptyIntArray())
    }
}
