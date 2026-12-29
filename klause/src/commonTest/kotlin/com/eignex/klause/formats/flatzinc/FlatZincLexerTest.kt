package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharReader
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class FlatZincLexerTest {

    @Test
    fun `identifiers split across chunks should preserve token positions`() {
        val lexer = FlatZincLexer(CharReader(perCharSource("var _x2;\nα3")))

        assertEquals(
            listOf(
                FznToken.Kw("var", 1, 1),
                FznToken.Ident("_x2", 1, 5),
                FznToken.Punct(";", 1, 8),
                FznToken.Ident("α3", 2, 1),
                FznToken.Eof(2, 3),
            ),
            lexer.tokenize(),
        )
    }

    @Test
    fun `a string literal should keep its escapes`() {
        val tokens = FlatZincLexer("\"hello \\\"world\\\"\\n\"").tokenize().dropLast(1)
        assertEquals("hello \"world\"\n", (tokens[0] as FznToken.StringLit).value)
    }

    @Test
    fun `hexadecimal and octal integer literals should tokenize with exact values`() {
        val tokens = FlatZincLexer(
            "0xA..0xF -0x1a 0X0 0o10..0o17 -0o7 0O10 -0x8000000000000000 0x7FFFFFFFFFFFFFFF -0o1000000000000000000000",
        ).tokenize().dropLast(1)

        val actual = tokens.map {
            when (it) {
                is FznToken.IntLit -> it.value
                is FznToken.Punct -> it.symbol
                else -> it
            }
        }
        assertEquals(
            listOf<Any>(
                10L, "..", 15L, -26L, 0L, 8L, "..", 15L, -7L, 8L,
                Long.MIN_VALUE, Long.MAX_VALUE, Long.MIN_VALUE,
            ),
            actual,
        )
    }

    @Test
    fun `malformed hexadecimal and octal literals should fail to lex`() {
        val malformed = listOf(
            "0x", "0o", "0xG", "0x1G", "0o8", "0o78",
            "0x8000000000000000", "0o1000000000000000000000",
        )
        for (bad in malformed) {
            assertFailsWith<FlatZincParseException>(bad) { FlatZincLexer(bad).tokenize() }
        }
    }

    @Test
    fun `hexadecimal and octal ranges should parse with exact integer bounds`() {
        val cases = listOf(
            "var 0xA..0xF: x; solve minimize x;" to (10L..15L),
            "var -0o10..0o7: x; solve minimize x;" to (-8L..7L),
        )
        for ((source, expected) in cases) {
            val program = parseFlatZinc(source)
            val xVar = program.intVarsByName.getValue("x")

            val values = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints[xVar] }
                .toSet()

            assertEquals(expected.toSet(), values, source)
        }
    }
}
