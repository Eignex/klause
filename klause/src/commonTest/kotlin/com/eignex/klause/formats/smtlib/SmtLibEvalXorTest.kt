package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtLibEvalXorTest {
    @Test
    fun `an asserted xor keeps all eight inputs in one odd parity relation`() {
        val source = admitAssertions("(xor a b c d e f g h)", bools = "a b c d e f g h")

        val parity = assertIs<Xor>(source.model.factors.single())
        assertEquals(1, parity.targetParity)
        assertEquals(8, source.model.numBoolVars)
        assertEquals(source.boolVarNames.values.map { Lit.make(it, true) }.toSet(), parity.literals.toSet())
    }

    @Test
    fun `a declared xor result shares even parity with its operands`() {
        for (inputs in listOf("a b", "a b c")) {
            val source = admitAssertions("(= r (xor $inputs))", bools = "$inputs r")

            val parity = assertIs<Xor>(source.model.factors.single())
            assertEquals(0, parity.targetParity)
            assertEquals(source.boolVarNames.values.map { Lit.make(it, true) }.toSet(), parity.literals.toSet())
        }
    }

    @Test
    fun `nested xor preserves the polarity of its inputs and result`() {
        val source = admitAssertions("(not (xor a (not b) c))", "a", "b", bools = "a b c")

        val parity = source.model.factors.filterIsInstance<Xor>().single()
        assertEquals(0, parity.targetParity)
        assertEquals(3, parity.literals.size)
        assertEquals(true, source.satisfyingAssignment().boolValue(source.boolVarNames.getValue("c")))
    }
}
