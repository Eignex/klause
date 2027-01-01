package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class Xcsp3TableTest {

    private fun rows(text: String, arity: Int): ShortRows = Compiler.Builder().parseShortRows(text, arity)

    @Test
    fun `an interval cell should give the table distinct bounds arrays`() {
        val r = rows("(0,1)(2,4..7)(*,3)", 2)

        assertTrue(r.short)
        assertEquals(listOf(0L, 1L, 2L, 4L, Long.MIN_VALUE, 3L), r.lo.toList())
        assertEquals(listOf(0L, 1L, 2L, 7L, Long.MAX_VALUE, 3L), r.hi.toList())
    }

    @Test
    fun `tuple and unary tables should preserve every parsed value`() {
        assertEquals(listOf(0L, 1L, 2L, 3L, 4L, 5L), rows("(0,1,2)(3,4,5)", 3).lo.toList())
        assertEquals(listOf(7L, 8L, 9L, 10L), rows(" 7 8 9 10 ", 1).lo.toList())
    }

    @Test
    fun `table cells should retain signed 64-bit limits`() {
        assertEquals(
            listOf(Long.MIN_VALUE, Long.MAX_VALUE),
            rows("${Long.MIN_VALUE} ${Long.MAX_VALUE}", 1).lo.toList(),
        )
    }

    @Test
    fun `table cells should reject overflowing integers`() {
        for (text in listOf("9223372036854775808", "-9223372036854775809", "0..9223372036854775808")) {
            assertFailsWith<IllegalArgumentException>(text) { rows(text, 1) }
        }
    }

    @Test
    fun `a table tuple wider than the variable list should raise a format error`() {
        assertFailsWith<UnsupportedXcsp3Exception> { rows("(0,1,2)", 2) }
    }

    @Test
    fun `table cells should reject reversed intervals`() {
        assertFailsWith<IllegalArgumentException> { rows("2..1", 1) }
    }

    @Test
    fun `extension with aliased supports or conflicts should be rejected`() {
        for (aliased in listOf("""<supports as="t"/>""", """<conflicts as="t"/>""")) {
            assertFailsWith<UnsupportedXcsp3Exception>(aliased) {
                Xcsp3.parse(
                    """<instance type="CSP">
                      <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                      <constraints>
                        <extension><list>x y</list><supports id="t">(0,1)</supports></extension>
                        <extension><list>x y</list>$aliased</extension>
                      </constraints>
                    </instance>""",
                )
            }
        }
        Xcsp3.parse(
            """<instance type="CSP">
              <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
              <constraints>
                <extension><list>x y</list><supports id="t">(0,1)</supports></extension>
                <extension><list>x y</list><supports>(0,1)</supports></extension>
              </constraints>
            </instance>""",
        )
    }
}
