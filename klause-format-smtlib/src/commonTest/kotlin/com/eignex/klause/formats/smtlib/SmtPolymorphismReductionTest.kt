package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SmtPolymorphismReductionTest {
    @Test
    fun `numeric subtyping never coerces invariant array sorts`() {
        val commands = SExprReader("""
            (declare-const a (Array Int Int))
            (declare-fun f ((Array Real Int)) Bool)
            (assert (f a))
        """.trimIndent()).readAll()

        assertFailsWith<UnsupportedSmtException> { captureSmtSource(commands, ExecutionControl.Never) }
    }

    @Test
    fun `fixed polymorphic families instantiate unobserved wide bitvector ranks`() {
        val parsed = admitSmt("""
            (declare-sort-parameter A)
            (declare-const a A)
            (declare-fun f (A) A)
            (assert (= (f a) a))
        """.trimIndent())
        val family = parsed.originalSource!!.polymorphicModel!!
        val sort = SmtSort.BitVector(129)

        val result = withSmtModelValues(parsed, { false }, { "0" }, { "0" }, ExecutionControl.Never) { values, _ ->
            val constant = family.instantiate("a", emptyList(), sort, values)
            val function = family.instantiate("f", listOf(sort), sort, values)
            constant to function
        }

        val constant = assertIs<SmtValue.BitVector>(result.first)
        val function = assertIs<SmtValue.Function>(result.second)
        assertEquals(129, constant.bits.length)
        assertEquals(constant, function.entries.single { it.first == listOf(constant) }.second)
    }

    @Test
    fun `finite instances alone cannot certify a universal assertion`() {
        val commands = SExprReader("""
            (declare-sort-parameter A)
            (declare-const a A)
            (declare-fun size (A) Int)
            (assert (>= (size a) 0))
        """.trimIndent()).readAll()
        val reduction = reduceSmtPolymorphism(captureSmtSource(commands, ExecutionControl.Never),
            ExecutionControl.Never)
        val values = object : SmtModelValues {
            override fun checkpoint(units: Long) = Unit
            override fun boolean(name: String): Boolean = false
            override fun integer(name: String): String = "0"
            override fun real(name: String): String = "0"
            override fun value(name: String): SmtValue = SmtValue.Boolean(false)
        }

        assertFailsWith<SmtSourceCheckingUnavailable> { reduction.checks.single().check(values) }
    }
}
