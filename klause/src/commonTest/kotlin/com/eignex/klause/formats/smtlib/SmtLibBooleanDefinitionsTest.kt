package com.eignex.klause.formats.smtlib

import kotlin.test.Test
import kotlin.test.assertEquals

class SmtLibBooleanDefinitionsTest {
    @Test
    fun `one comparison should not allocate a singleton Boolean wrapper`() {
        for (sort in listOf("Int", "Real")) {
            val source = admitSmt("(declare-const x $sort) (assert (not (<= x 0)))")

            assertEquals(0, source.model.numBoolVars)
        }
    }

    @Test
    fun `neutral and repeated operands should retain the source literal truth`() {
        for (expression in listOf("(and p true p)", "(or p false p)")) {
            for (truth in listOf(false, true)) {
                assertEquals(truth, definedTruth(expression, truth))
            }
        }
    }

    @Test
    fun `Boolean equivalence identities should preserve either input polarity`() {
        for (truth in listOf(false, true)) {
            val expressions = listOf(
                "(= p p)" to true,
                "(= p (not p))" to false,
                "(= p true)" to truth,
                "(= p false)" to !truth,
                "(= true p)" to truth,
                "(= false p)" to !truth,
            )
            for ((expression, expected) in expressions) {
                assertEquals(expected, definedTruth(expression, truth))
            }
        }
    }

    // The value of `expression` over a Boolean `p` that is fixed to `truth`.
    private fun definedTruth(expression: String, truth: Boolean): Boolean {
        val source = admitAssertions("(= p $truth)", "(= q $expression)", bools = "p q", reals = "x")
        return source.satisfyingAssignment().boolValue(source.boolVarNames.getValue("q"))
    }
}
