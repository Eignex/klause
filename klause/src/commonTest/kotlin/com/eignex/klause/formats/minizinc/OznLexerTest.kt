package com.eignex.klause.formats.minizinc

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class OznLexerTest {

    @Test
    fun `malformed tokens should fail during lexing`() {
        val cases = listOf(
            """"abc""" to """"abc"""",
            "/* comment" to "/* comment */",
            "x @ y" to "x + y",
        )
        for ((invalid, valid) in cases) {
            assertFailsWith<OznParseException>(invalid) { OznLexer(invalid).tokenize() }
            OznLexer(valid).tokenize()
        }
    }

    @Test
    fun `each token should carry the 1-based source line it starts on`() {
        // "a" on line 1; "=", "1", ";" on line 2; "x" on line 4 (line 3 is blank).
        val tokens = OznLexer("a\n= 1;\n\nx").tokenize()
        assertEquals(1, tokens.first { it.text == "a" }.line)
        assertEquals(2, tokens.first { it.text == "1" }.line)
        assertEquals(4, tokens.first { it.text == "x" }.line)
        assertEquals(4, tokens.last().line)
    }

    @Test
    fun `a float literal with a signed exponent should lex as one float token`() {
        val nums = OznLexer("1.5e-8").tokenize().filter {
            it.kind == OznTokenKind.FLOAT || it.kind == OznTokenKind.INT
        }
        assertEquals(1, nums.size)
        assertEquals(OznTokenKind.FLOAT, nums[0].kind)
        assertEquals("1.5e-8", nums[0].text)
    }
}
