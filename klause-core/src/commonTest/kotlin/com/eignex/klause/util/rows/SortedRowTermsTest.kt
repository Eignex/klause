package com.eignex.klause.util.rows

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertContentEquals

class SortedRowTermsTest {
    @Test
    fun `sorted row columns should retain their nonzero coefficients at full width`() {
        val wide = parseBigInt("-18446744073709551616")
        val terms = linkedMapOf(8 to wide, 6 to BIG_ZERO, 2 to BIG_ONE)

        val (columns, coefficients) = sortedRowTerms(terms, BigInt::isZero)

        assertContentEquals(intArrayOf(2, 8), columns)
        assertContentEquals(arrayOf(BIG_ONE, wide), coefficients)
    }
}
