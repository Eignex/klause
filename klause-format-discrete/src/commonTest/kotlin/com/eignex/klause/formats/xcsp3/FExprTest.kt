package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class FExprTest {
    @Test
    fun `a truncated intension call should fail with a format error`() {
        assertFailsWith<IllegalArgumentException> { FExpr.parse("eq(") }
    }

    @Test
    fun `set literals normalize intervals at both integer endpoints`() {
        val set = assertIs<FExpr.SetLit>(FExpr.parse("{2147483647,0..2147483646,-2147483648..0,2147483647}"))

        assertEquals(listOf(Int.MIN_VALUE..Int.MAX_VALUE), set.intervals)
    }

    @Test
    fun `equivalent member sequences compare without visiting members`() {
        val whole = FExpr.parse("{-2147483648..2147483647}")
        val split = FExpr.parse("{-2147483648..0,1..2147483647}")

        assertEquals(whole, split)
        assertEquals(whole.hashCode(), split.hashCode())
    }

    @Test
    fun `set literal member lists preserve source order and duplicates`() {
        val parsed = assertIs<FExpr.SetLit>(FExpr.parse("{4,1..3,2,6..7}"))
        val expected = FExpr.SetLit(listOf(4, 1, 2, 3, 2, 6, 7))

        assertEquals(expected.values, parsed.values)
        assertEquals(expected, parsed)
        assertEquals(expected.hashCode(), parsed.hashCode())
    }

    @Test
    fun `substitute should parse expression and set arguments`() {
        assertEquals(
            FExpr.parse("eq(add(x,1),y)"),
            FExpr.substitute(FExpr.parse("eq(%0,%1)"), listOf("add(x,1)", "y")),
        )
        assertEquals(
            FExpr.parse("in(x,{1,3..5})"),
            FExpr.substitute(FExpr.parse("in(%0,%1)"), listOf("x", "{1,3..5}")),
        )
        assertEquals(
            FExpr.parse("le(x,1)"),
            FExpr.substitute(FExpr.parse("%0(%1,%2)"), listOf("le", "x", "1")),
        )
    }
}
