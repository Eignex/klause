package com.eignex.klause.util

internal class ContiguousColumnPromotion(private val chargeCopy: (Long) -> Boolean) {
    fun supports(size: Int, bytesPerValue: Int): Boolean = size in 1..COLUMN_PROMOTION_MAX_BYTES / bytesPerValue

    fun admit(pageCount: Int, size: Int): Boolean =
        pageCount == 1 || chargeCopy(size * 2L + 4L)
}
