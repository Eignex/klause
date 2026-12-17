package com.eignex.klause.util

internal class ContiguousColumnPromotion(private val chargeCopy: (Long) -> Boolean) {
    fun supports(size: Int, bytesPerValue: Int): Boolean = size in 1..MAX_REPLACEMENT_BYTES / bytesPerValue

    fun admit(pageCount: Int, size: Int): Boolean =
        pageCount == 1 || chargeCopy(size * 2L + 4L)

    private companion object {
        // Bound both the overlapping allocation and the extra capacity retained if the column later empties.
        const val MAX_REPLACEMENT_BYTES = 4_096
    }
}
