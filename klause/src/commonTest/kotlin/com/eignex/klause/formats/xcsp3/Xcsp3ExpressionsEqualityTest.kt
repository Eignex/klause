package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals

class Xcsp3ExpressionsEqualityTest {
    @Test
    fun `a middle equality operand needs the same channels as an end operand`() {
        val vars = """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>"""
        for ((middle, end) in listOf(
            "eq(x,eq(y,1),z)" to "eq(eq(y,1),x,z)",
            "not(eq(x,eq(y,1),z))" to "not(eq(eq(y,1),x,z))",
        )) {
            val actual = parse("<intension>$middle</intension>", vars).problem
            val reference = parse("<intension>$end</intension>", vars).problem

            assertEquals(reference.numIntVars, actual.numIntVars, middle)
            assertEquals(reference.numBoolVars, actual.numBoolVars, middle)
            assertEquals(reference.solutions(3), actual.solutions(3), middle)
        }
    }
}
