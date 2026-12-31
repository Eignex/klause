package com.eignex.klause.util.rows

import com.eignex.util.numbers.gcdMagnitude
import kotlin.test.Test
import kotlin.test.assertContentEquals

class RowGcdsTest {
    @Test
    fun `each divisor should exclude exactly its own coefficient`() {
        val coefficients = longArrayOf(6L, -10L, 15L)
        val gcd: (Long, Long) -> Long = { left, right -> gcdMagnitude(left, right).toLong() }
        val gcds = RowGcds.of(coefficients.size, coefficients::get, gcd)

        val divisors = LongArray(coefficients.size) { gcds.excluding(it, gcd) }

        assertContentEquals(longArrayOf(5L, 3L, 2L), divisors)
    }
}
