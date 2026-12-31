package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class ConstListTest {

    @Test
    fun `constsOf should keep Long width past the 32-bit range`() {
        val consts = constsOf(longArrayOf(1, Int.MAX_VALUE.toLong() + 1))

        assertIs<LongConsts>(consts)
        assertEquals(Int.MAX_VALUE.toLong() + 1, consts.at(1))
    }

    @Test
    fun `negated should widen instead of wrapping at Int MIN_VALUE`() {
        val negated = constsOf(longArrayOf(Int.MIN_VALUE.toLong())).negated()

        assertEquals(-Int.MIN_VALUE.toLong(), negated.at(0))
    }

    @Test
    fun `negated should reject a coefficient whose opposite exceeds Long range`() {
        val values = longArrayOf(1, Long.MIN_VALUE)

        assertFailsWith<ArithmeticException> { constsOf(values).negated() }
        values[1]++
        assertEquals(Long.MAX_VALUE, constsOf(values).negated().at(1))
    }

    @Test
    fun `maxAbs should saturate at Long MIN_VALUE`() {
        val consts = constsOf(longArrayOf(Long.MIN_VALUE))

        assertEquals(Long.MAX_VALUE, consts.maxAbs)
    }
}
