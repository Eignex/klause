package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray

private const val VARIABLES_PER_PAGE = 256

internal class FactorOccurrences(
    private val ids: IntArray,
    private val start: Int = 0,
    private val end: Int = ids.size,
) {
    val size: Int get() = end - start

    fun isEmpty(): Boolean = start == end

    operator fun get(index: Int): Int = ids[start + index]

    operator fun iterator(): IntIterator = object : IntIterator() {
        private var next = start
        override fun hasNext(): Boolean = next < end
        override fun nextInt(): Int = ids[next++]
    }

    inline fun forEach(action: (Int) -> Unit) {
        for (i in start until end) action(ids[i])
    }

    inline fun any(predicate: (Int) -> Boolean): Boolean {
        forEach { if (predicate(it)) return true }
        return false
    }

    inline fun none(predicate: (Int) -> Boolean): Boolean = !any(predicate)

    fun toIntArray(): IntArray = if (isEmpty()) emptyIntArray() else ids.copyOfRange(start, end)
}

/** Factor IDs in ascending order, with one entry per distinct variable in a scored factor. */
internal class BooleanOccurrenceIndex private constructor(
    private val ends: IntArray,
    private val pages: Array<out Page>,
) {
    val arrays: Array<IntArray> by lazy { Array(ends.size) { this[it].toIntArray() } }

    operator fun get(variable: Int): FactorOccurrences {
        val withinPage = variable % VARIABLES_PER_PAGE
        return when (val page = pages[variable / VARIABLES_PER_PAGE]) {
            is Packed -> FactorOccurrences(page.ids, if (withinPage == 0) 0 else ends[variable - 1], ends[variable])
            is Separate -> FactorOccurrences(page.rows[withinPage])
        }
    }

    // Preparation has exclusive access until the occurrence lists are filled.
    fun write(variable: Int, index: Int, factor: Int) {
        when (val page = pages[variable / VARIABLES_PER_PAGE]) {
            is Packed -> page.ids[index] = factor
            is Separate -> page.rows[variable % VARIABLES_PER_PAGE][index] = factor
        }
    }

    private sealed interface Page
    private class Packed(val ids: IntArray) : Page
    private class Separate(val rows: Array<IntArray>) : Page

    companion object {
        // Reuse counts as the write positions once the row boundaries are saved.
        suspend fun SequenceScope<LocalSearchProblem?>.allocateBooleanOccurrences(
            counts: IntArray,
        ): BooleanOccurrenceIndex {
            val ends = IntArray(counts.size)
            yield(null)
            val pages = ArrayList<Page>()
            for (from in counts.indices step VARIABLES_PER_PAGE) {
                val end = from + minOf(VARIABLES_PER_PAGE, counts.size - from)
                var size = 0L
                for (v in from until end) size += counts[v].toLong()
                if (size <= Int.MAX_VALUE - 8L) {
                    var offset = 0
                    for (v in from until end) {
                        val count = counts[v]
                        counts[v] = offset
                        offset += count
                        ends[v] = offset
                    }
                    pages.add(Packed(if (offset == 0) emptyIntArray() else IntArray(offset)))
                } else {
                    // A page may contain more postings than a single array can address.
                    val rows = Array(end - from) { v ->
                        val count = counts[from + v]
                        counts[from + v] = 0
                        if (count == 0) emptyIntArray() else IntArray(count)
                    }
                    pages.add(Separate(rows))
                }
                yield(null)
            }
            return BooleanOccurrenceIndex(ends, pages.toTypedArray())
        }
    }
}
