package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.TranscendentalProblem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SmtLibAdmissionEncodingTest {
    @Test
    fun `an open product with reduced arithmetic should retain only declared names in its model`() {
        val prefix = "(declare-const |x 1| Int) (declare-const y Int) (assert (= (* |x 1| y) 6)) "
        val terms = listOf("(div |x 1| y)", "(mod |x 1| y)", "(** y |x 1|)", "(to_int (/ 1.0 (to_real y)))")
        for (expression in terms) {
            val source = admitSmt(prefix + "(assert (= $expression 1))")

            assertEquals(setOf("|x 1|", "y"), source.intVarNames.keys, expression)
            assertEquals(source.intVarNames, source.encodingIntVarNames.filterKeys { it in source.intVarNames })
            val factorModel = source.source.factorProblem
                ?: assertNotNull(assertIs<TranscendentalProblem>(source.source.originalSource).factorModel)
            assertTrue(factorModel.numIntVars > source.intVarNames.size, expression)
            assertTrue(source.sourceChecks.isNotEmpty(), expression)
            assertEquals(setOf("|x 1|", "y"), source.sourceBindings.map { it.declaration.name }.toSet())
        }
    }
}
