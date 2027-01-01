package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class Xcsp3GlobalsOrderedTest {
    @Test
    fun `ordered case selects the direction and strictness with or without list tags`() {
        val vars = """<var id="x">1</var><var id="y">0..2</var>"""
        for ((case, allowed) in listOf(
            "strictlyIncreasing" to listOf(2L),
            "increasing" to listOf(1L, 2L),
            "strictlyDecreasing" to listOf(0L),
            "decreasing" to listOf(0L, 1L),
        )) {
            for (list in listOf("<list>x y</list>", "x y")) {
                val parsed = parse("""<ordered case="$case">$list</ordered>""", vars)

                assertEquals(allowed.map { listOf(1L, it) }.toSet(), solutions(parsed, 2), "$case $list")
            }
        }
    }

    @Test
    fun `ordered compares every adjacent pair of tuples lexicographically`() {
        val parsed = parse(
            "<ordered><list>a b</list><list>x c</list><list>b d</list><operator>lt</operator></ordered>",
            """<var id="x">0..3</var><var id="a">1</var><var id="b">2</var><var id="c">3</var><var id="d">4</var>""",
        )

        assertEquals(setOf(listOf(1L), listOf(2L)), solutions(parsed, 1))
    }

    @Test
    fun `ordered matrix compares both rows and columns`() {
        val parsed = parse(
            "<ordered><matrix>(a,x)(y,b)</matrix><operator>lt</operator></ordered>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="a">0</var><var id="b">0</var>""",
        )

        assertEquals(setOf(listOf(1L, 1L)), solutions(parsed, 2))
    }

    @Test
    fun `ordered rejects unknown shorthand`() {
        val error = assertFailsWith<UnsupportedXcsp3Exception> {
            parse("""<ordered case="sideways"><list>x y</list></ordered>""",
                """<var id="x">0</var><var id="y">0</var>""")
        }

        assertTrue("sideways" in error.message.orEmpty())
    }
}
