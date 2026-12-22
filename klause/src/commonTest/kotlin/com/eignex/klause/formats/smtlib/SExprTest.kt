package com.eignex.klause.formats.smtlib

import com.eignex.util.io.CharSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class SExprTest {
    @Test
    fun `comments should terminate adjacent bare tokens`() {
        val source = "(assert true; comment with a closing parenthesis )\n)"

        val expressions = SExprReader(source).readAll()

        assertEquals(listOf(SExpr.SList(listOf(SExpr.Atom("assert"), SExpr.Atom("true")))), expressions)
    }

    @Test
    fun `malformed numeral and symbol tokens are rejected immediately`() {
        for (token in listOf("01", "00.1", "1.", "#b102", "#xg", "abc:def", "|a\\b|")) {
            assertFailsWith<UnsupportedSmtException>(token) { SExprReader("(echo $token)").readAll() }
        }
    }

    @Test
    fun `quoted numeric symbols remain distinct from numeral tokens`() {
        val expressions = SExprReader("(|1| 1 |true| true)").readAll()

        assertEquals(listOf(SExpr.SList(listOf(SExpr.Atom("|1|"), SExpr.Atom("1"),
            SExpr.Atom("|true|"), SExpr.Atom("true")))), expressions)
    }

    @Test
    fun `reading a complete command should not pull the next source chunk`() {
        var pulls = 0
        val chunks = ArrayDeque(listOf("(assert\n", "  (> x 10))(check-sat)", "(exit)"))
        val source = object : CharSource {
            override fun next(): String? {
                pulls++
                return chunks.removeFirstOrNull()
            }

            override fun close() = Unit
        }
        val reader = SExprReader(source)

        val first = reader.readCommandOrNull()
        assertEquals(2, pulls)
        assertEquals("(assert (> x 10))", first?.smtText())

        val second = reader.readCommandOrNull()
        assertEquals(2, pulls)
        assertEquals("(check-sat)", second?.smtText())

        val third = reader.readCommandOrNull()
        assertEquals(3, pulls)
        assertEquals("(exit)", third?.smtText())
    }
}
