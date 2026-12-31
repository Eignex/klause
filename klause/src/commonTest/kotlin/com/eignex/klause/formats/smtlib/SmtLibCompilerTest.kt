package com.eignex.klause.formats.smtlib

import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class SmtLibCompilerTest {
    @Test
    fun `SMT format errors should identify the offending symbol or operator`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const x Bool)" to "'x'",
            "(declare-const x Int) (assert (= x (ite true 1)))" to "ite",
            "(define-fun f ((x BitVec)) Int x)" to "'BitVec'",
        )
        for ((script, symbol) in cases) {
            val error = assertFailsWith<UnsupportedSmtException> { admitSmt(script) }
            assertTrue(symbol in error.message.orEmpty(), error.message)
        }
    }
}
