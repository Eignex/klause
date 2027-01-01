package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals

class Xcsp3GlobalsLoadsTest {
    @Test
    fun `packing only channels reachable bins and counts repeated items in each row`() {
        val vars = """<var id="x">-1 1</var><array id="l" size="[3]">0 5</array>"""
        for ((capacity, expected) in listOf(
            "<loads>l[]</loads>" to setOf(listOf(-1L, 5L, 0L, 0L), listOf(1L, 0L, 0L, 5L)),
            "<limits>4 0 5</limits>" to setOf(listOf(1L)),
        )) {
            val parsed = parse(
                """<binPacking startIndex="-1"><list>x x</list><sizes>2 3</sizes>$capacity</binPacking>""",
                vars,
            )

            assertEquals(2, parsed.problem.numBoolVars, capacity)
            assertEquals(expected, solutions(parsed, expected.first().size), capacity)
        }
    }
}
