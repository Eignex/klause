package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.bool.Xor
import kotlin.test.Test
import kotlin.test.assertEquals

class Xcsp3ExpressionsXorTest {
    @Test
    fun `asserted xor keeps a single odd parity relation`() {
        val parsed = parse(
            "<intension>xor(x,not(y),z)</intension>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>""",
        )

        val parity = factorsOf(parsed).filterIsInstance<Xor>().single()
        assertEquals(1, parity.targetParity)
        assertEquals(3, parity.literals.size)
        assertEquals(
            setOf(listOf(0L, 0L, 0L), listOf(0L, 1L, 1L), listOf(1L, 0L, 1L), listOf(1L, 1L, 0L)),
            solutions(parsed, 3),
        )
    }

    @Test
    fun `nested xor includes the result literal in even parity`() {
        val parsed = parse(
            "<intension>not(xor(x,y,x))</intension>",
            """<var id="x">0..1</var><var id="y">0..1</var>""",
        )

        val parity = factorsOf(parsed).filterIsInstance<Xor>().single()
        assertEquals(0, parity.targetParity)
        assertEquals(4, parity.literals.size)
        assertEquals(setOf(listOf(0L, 0L), listOf(1L, 0L)), solutions(parsed, 2))
    }
}
