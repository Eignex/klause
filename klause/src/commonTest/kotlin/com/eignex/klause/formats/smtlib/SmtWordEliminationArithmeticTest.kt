package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.transcendental.execute
import com.eignex.klause.solver.plan.FiniteEngine
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

// Scripts whose words stand beside a term that no factor of a problem states.
class SmtWordEliminationArithmeticTest {
    @Test
    fun `a word selected by a real function should be read back`() {
        val parsed = admitSmt("(declare-const w (_ BitVec 2)) (assert (= w (ite (> (log 2.0) 0.0) #b10 #b01)))")

        val source = assertIs<TranscendentalProblem>(parsed.source.originalSource)
        val result = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result

        val model = parsed.reconstructModel(assertIs<OpenTheoryResult.Sat>(result).assignment)

        assertEquals(SmtValue.BitVector("10"), model.values.single().second)
    }

    @Test
    fun `a division by a word that may be zero should be euclidean`() {
        val parsed = admitSmt(
            "(declare-const w (_ BitVec 4)) (assert (= (div (- 29) (ubv_to_int w)) (- 8))) " +
                "(assert (= (mod (- 29) (ubv_to_int w)) 3)) (assert (= w #b0100))",
        )

        assertEquals(SmtValue.BitVector("0100"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `a division by a zero word should take any value`() {
        for (operator in listOf("div", "mod")) {
            val parsed = admitSmt(
                "(declare-const w (_ BitVec 4)) (assert (= ($operator 7 (ubv_to_int w)) 90)) (assert (= w #b0000))",
            )

            assertIs<OpenTheoryResult.Sat>(parsed.solveThroughSetup(), operator)
        }
    }

    @Test
    fun `divisions by equal zero words should agree`() {
        for (operator in listOf("div", "mod", "/")) {
            val parsed = admitSmt(
                "(declare-const v (_ BitVec 2)) (declare-const w (_ BitVec 2)) " +
                    "(assert (distinct ($operator 7 (ubv_to_int v)) ($operator 7 (ubv_to_int w)))) " +
                    "(assert (= v #b00)) (assert (= w #b00))",
            )

            assertIs<OpenTheoryResult.Unsat>(parsed.solveThroughSetup(), operator)
        }
    }

    @Test
    fun `a conversion to a word should be allowed beside a division that may be by zero`() {
        val parsed = admitSmt(
            "(declare-const n Int) (declare-const d Int) (assert (= (ubv_to_int ((_ int_to_bv 4) n)) 3)) " +
                "(assert (= n 19)) (assert (= d 0)) (assert (= (div n d) 5))",
        )

        assertEquals(
            mapOf("n" to SmtValue.Integer("19"), "d" to SmtValue.Integer("0")),
            parsed.modelValues(),
        )
    }

    @Test
    fun `an integer power may have a word as its exponent`() {
        val parsed = admitSmt("(declare-const w (_ BitVec 4)) (assert (= (** 2 (ubv_to_int w)) 8))")

        assertIs<TranscendentalProblem>(parsed.source.originalSource)
    }

    @Test
    fun `a polynomial power should reject a word as its exponent`() {
        val declaration = "(declare-const w (_ BitVec 4)) "

        assertFailsWith<UnsupportedSmtException> { admitSmt("$declaration (assert (= (^ 2 (ubv_to_int w)) 8))") }
        admitSmt("$declaration (assert (= (^ (ubv_to_int w) 2) 9))")
    }

    @Test
    fun `an objective beside words should keep a coefficient that no double holds`() {
        val parsed = admitSmt(
            "(declare-const w (_ BitVec 2)) (declare-const r Real) (assert (= r (to_real (ubv_to_int w)))) " +
                "(maximize (/ r 3))",
        )

        val coefficient = assertNotNull(parsed.quadraticObjective).terms.single().coefficient

        assertEquals("1/3", "${coefficient.numerator}/${coefficient.denominator}")
        assertEquals(ObjectiveSense.MAXIMIZE, parsed.sense)
    }

    @Test
    fun `a second objective beside words should be rejected`() {
        val script = "(declare-const w (_ BitVec 4)) (minimize (ubv_to_int w)) "

        assertFailsWith<UnsupportedSmtException> { admitSmt("$script (minimize (- (ubv_to_int w)))") }
        admitSmt(script)
    }

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(assertIs<OpenTheoryResult.Sat>(solveThroughSetup()).assignment)
            .values.associate { it.first.name to it.second }
}
