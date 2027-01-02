package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class RowGcds @PublishedApi internal constructor(
    @PublishedApi internal val prefix: LongArray,
    @PublishedApi internal val suffix: LongArray,
) {
    inline fun excluding(index: Int, gcd: (Long, Long) -> Long): Long =
        gcd(prefix[index], suffix[index + 1])

    @InternalKlauseApi
    companion object {
        inline fun of(size: Int, coefficient: (Int) -> Long, gcd: (Long, Long) -> Long): RowGcds {
            val prefix = LongArray(size + 1)
            val suffix = LongArray(size + 1)
            for (index in 0 until size) prefix[index + 1] = gcd(prefix[index], coefficient(index))
            for (index in size - 1 downTo 0) suffix[index] = gcd(suffix[index + 1], coefficient(index))
            return RowGcds(prefix, suffix)
        }
    }
}
