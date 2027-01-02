package com.eignex.klause.formats.smtlib

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

// Scripts whose real functions stand beside words, and rejection when mixed with theories.
class SmtRealFunctionsTest {
    @Test
    fun `an irrational function result should be read back beside a word`() {
        val parsed = admitSmt(
            "(declare-const w (_ BitVec 2)) (declare-const x Real) (declare-const y Real) (assert (= w #b01)) " +
                "(assert (= x 1.0)) (assert (= y (exp x)))",
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup()).assignment
        val values = parsed.reconstructModel(assignment).values.associate { it.first.name to it.second }

        assertEquals(SmtValue.BitVector("01"), values.getValue("w"))
        assertTrue("exp" in assertIs<SmtValue.Real>(values.getValue("y")).term)
    }

    @Test
    fun `real functions beside functions arrays or datatypes should decline`() {
        val scripts = listOf(
            "(declare-fun f (Real) Int) (declare-const x Real) (assert (= (f (log x)) 0))",
            "(declare-const a (Array Real Int)) (assert (= (select a (exp 1.0)) 1))",
            "(declare-datatype Box ((box (field Real)))) (assert (= (field (box (exp 1.0))) 1.0))",
        )
        for (script in scripts) {
            val result = assertIs<OpenTheoryResult.Unknown>(admitSmt(script).solveSource(), script)
            assertEquals(TerminationReason.RepresentationDeclined, result.reason, script)
        }
    }
}
