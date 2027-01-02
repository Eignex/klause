package com.eignex.klause.propagation

private const val REASON_PAGE_SHIFT = 10
private const val REASON_PAGE_SIZE = 1 shl REASON_PAGE_SHIFT
private const val REASON_PAGE_MASK = REASON_PAGE_SIZE - 1

// Conflict reporting only needs a factor ID for variables actually forced by a factor.
internal class RootBoolReasons(private val size: Int) {
    private val pages = arrayOfNulls<IntArray>(((size.toLong() + REASON_PAGE_MASK) shr REASON_PAGE_SHIFT).toInt())

    operator fun get(variable: Int): Int =
        pages[variable shr REASON_PAGE_SHIFT]?.get(variable and REASON_PAGE_MASK) ?: -1

    operator fun set(variable: Int, factor: Int) {
        if (factor < 0) return
        val index = variable shr REASON_PAGE_SHIFT
        val page = pages[index] ?: IntArray(minOf(REASON_PAGE_SIZE, size - (index shl REASON_PAGE_SHIFT))) { -1 }
            .also { pages[index] = it }
        page[variable and REASON_PAGE_MASK] = factor
    }
}
