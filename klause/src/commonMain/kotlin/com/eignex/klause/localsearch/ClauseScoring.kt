package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.ClauseInvariant

// A page exists only when it contains a clause with an indexed literal scope.
internal class ClauseScoring(private val size: Int) {
    private val pages = arrayOfNulls<Array<ClauseInvariant?>>(((size.toLong() + MASK) ushr SHIFT).toInt())
    var usedPages = 0
        private set
    var indexedCount: Int = 0
        private set

    operator fun get(id: Int): ClauseInvariant =
        pages[id ushr SHIFT]?.get(id and MASK) ?: ClauseInvariant.short

    fun add(id: Int, invariant: ClauseInvariant) {
        if (invariant === ClauseInvariant.short) return
        val page = id ushr SHIFT
        val entries = pages[page] ?: arrayOfNulls<ClauseInvariant>(minOf(WIDTH, size - (page shl SHIFT))).also {
            pages[page] = it
            usedPages++
        }
        entries[id and MASK] = invariant
        indexedCount++
    }

    private companion object {
        const val SHIFT = 8
        const val WIDTH = 1 shl SHIFT
        const val MASK = WIDTH - 1
    }
}
