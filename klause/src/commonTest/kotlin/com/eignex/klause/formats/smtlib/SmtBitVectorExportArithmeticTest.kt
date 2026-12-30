package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class SmtBitVectorExportArithmeticTest {
    @Test
    fun `a word read as an integer should agree with its bits`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const n Int) " +
                "(assert (= (ubv_to_int w) n)) (assert (< 13 n 15))",
        )

        val values = parsed.modelValues()

        assertEquals(mapOf("w" to SmtValue.BitVector("1110"), "n" to SmtValue.Integer("14")), values)
    }

    @Test
    fun `a word should not reach an integer past its width`() {
        val parsed = export("(declare-const w (_ BitVec 4)) (assert (> (ubv_to_int w) 15))")

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a negative integer should wrap into its word`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const n Int) " +
                "(assert (= n (- 7))) (assert (= w ((_ int_to_bv 4) n)))",
        )

        assertEquals(SmtValue.BitVector("1001"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `a script whose only words are conversions of an integer should be exported`() {
        val parsed = export(
            "(declare-const n Int) (assert (= (ubv_to_int ((_ int_to_bv 4) n)) 3)) (assert (< 3 n 32))",
        )

        assertEquals(SmtValue.Integer("19"), parsed.modelValues().getValue("n"))
    }

    @Test
    fun `a script introducing bitvectors only by integer conversion should solve through snapshot admission`() {
        for (operator in listOf("int_to_bv", "int2bv")) {
            val script = "(declare-const x Int) (assert (= ((_ $operator 8) x) ((_ $operator 8) 1))) (check-sat)"

            val admitted = admitSmt(script)

            assertEquals(1L, assertIs<SmtValue.Integer>(admitted.modelValues().getValue("x")).value.toLong().mod(256L))
        }
    }

    @Test
    fun `a contradictory integer to bitvector conversion should refute snapshot admission`() {
        for (operator in listOf("int_to_bv", "int2bv")) {
            val script = "(declare-const x Int) (assert (= ((_ $operator 8) x) ((_ $operator 8) 1))) " +
                "(assert (= x 2)) (check-sat)"

            assertIs<OpenTheoryResult.Unsat>(admitSmt(script).solveSource())
        }
    }

    @Test
    fun `a script introducing bitvectors only by integer conversion should solve in an incremental session`() {
        for (operator in listOf("int_to_bv", "int2bv")) {
            val script = "(declare-const x Int) (assert (= ((_ $operator 8) x) ((_ $operator 8) 1))) (check-sat)"

            assertEquals(listOf("sat"), nativeReplies(script))
        }
    }

    @Test
    fun `a pure integer script should not trigger bitvector export`() {
        assertNull(exportOrNull("(declare-const x Int) (assert (= x 1)) (check-sat)"))
    }

    @Test
    fun `a word and a real should share a model`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const r Real) " +
                "(assert (= (to_real (ubv_to_int w)) (* 2.0 r))) (assert (= r 3.0))",
        )

        val values = parsed.modelValues()

        assertEquals(mapOf("w" to SmtValue.BitVector("0110"), "r" to SmtValue.Real("3.0")), values)
    }

    @Test
    fun `a strict real comparison should exclude its bound`() {
        val parsed = export(
            "(declare-const w (_ BitVec 1)) (declare-const r Real) " +
                "(assert (= w (ite (< r 1.0) #b1 #b0))) (assert (= w #b1)) (assert (>= r 1.0))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `different reals should lie on one side of each other`() {
        val parsed = export(
            "(declare-const w (_ BitVec 1)) (declare-const r Real) " +
                "(assert (= w (ite (= r 1.0) #b1 #b0))) (assert (= w #b0)) (assert (<= 1.0 r 1.0))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a comparison under a premise asserted later should hold`() {
        val parsed = export(
            "(declare-const p Bool) (declare-const w (_ BitVec 4)) (declare-const n Int) " +
                "(assert (=> p (> n 5))) (assert p) (assert (= n (ubv_to_int w))) (assert (= w #b0101))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a comparison equal to a premise denied later should fail`() {
        val parsed = export(
            "(declare-const p Bool) (declare-const w (_ BitVec 4)) (declare-const n Int) " +
                "(assert (= p (> n 5))) (assert (not p)) (assert (= n (ubv_to_int w))) (assert (= w #b0110))",
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a bit past machine precision should keep its weight`() {
        val value = (BIG_ONE shl 69).toString()
        val parsed = export(
            "(declare-const w (_ BitVec 70)) (declare-const n Int) " +
                "(assert (= n $value)) (assert (= (ubv_to_int w) n))",
        )

        assertEquals(SmtValue.BitVector("1" + "0".repeat(69)), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `the bounds of undeclared integers should hold for the constants of the source`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const n Int) (assert (= n (ubv_to_int w))) (assert (= n 3))",
            unboundedIntHi = 2,
        )

        assertIs<OpenTheoryResult.Unsat>(parsed.solveSource())
    }

    @Test
    fun `a maximized integer should keep its coefficient and direction`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const n Int) (assert (= n (ubv_to_int w))) " +
                "(maximize (+ (* 2 n) 3))",
        )

        val objective = assertNotNull(parsed.objective)

        assertEquals(ObjectiveSense.MAXIMIZE, parsed.sense)
        assertEquals(2L, objective.intCoefficients[parsed.intVarNames.getValue("n")])
        assertEquals(3L, objective.constant)
    }

    @Test
    fun `a real division by a word should multiply back`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const x Real) (assert (distinct w #b0000)) " +
                "(assert (= (/ x (to_real (ubv_to_int w))) 7.0)) (assert (= x 21.0))",
        )

        assertEquals(SmtValue.BitVector("0011"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `an exponent should have the value that later assertions give it`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (declare-const m Int) (declare-const n Int) " +
                "(assert (= (^ (ubv_to_int w) n) 9)) (assert (= n m)) (assert (= m 2))",
        )

        assertEquals(SmtValue.BitVector("0011"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `a power with an exponent past machine range should keep its sign`() {
        val parsed = export(
            "(declare-const w (_ BitVec 4)) (assert (= (ubv_to_int w) (- 3 (^ (- 1) 4294967297))))",
        )

        assertEquals(SmtValue.BitVector("0100"), parsed.modelValues().getValue("w"))
    }

    @Test
    fun `an integer power with a negative exponent should count as a real`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$REAL_FUNCTION (declare-const n Int) (assert (= n 2)) (assert (distinct (f (** n (- 1))) (f 0.0)))",
        )
    }

    @Test
    fun `an exponent that no integer satisfies should refute the script`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$REAL_FUNCTION (declare-const b Int) (declare-const n Int) (assert (= (* 2 n) 1)) " +
                "(assert (= (f (** b n)) 0.0))",
        )
    }

    @Test
    fun `a qualified integer should count as a real`() {
        assertSolves<OpenTheoryResult.Unsat>(
            "$REAL_FUNCTION (declare-const n Int) (assert (= n 2)) " +
                "(assert (or (distinct (f (as n Int)) (f 2.0)) (distinct (f ((as + Int) n 1)) (f 3.0))))",
        )
    }

    @Test
    fun `an objective should keep a coefficient that no double holds`() {
        val parsed = export(
            "(declare-fun f (Int) Int) (declare-const r Real) (assert (<= r (to_real (f 1)))) (maximize (/ r 3))",
        )

        val coefficient = assertNotNull(parsed.quadraticObjective).terms.single().coefficient

        assertEquals("1/3", "${coefficient.numerator}/${coefficient.denominator}")
    }

    @Test
    fun `an objective should keep a coefficient past the machine range`() {
        val parsed = export(
            "(declare-const w (_ BitVec 2)) (declare-const n Int) (assert (= n (ubv_to_int w))) " +
                "(minimize (* 100000000000000000000 n))",
        )

        val coefficient = assertNotNull(parsed.quadraticObjective).terms.single().coefficient

        assertEquals("100000000000000000000", coefficient.numerator.toString())
    }

    private companion object {
        const val REAL_FUNCTION = "(declare-fun f (Real) Real)"
    }

    private fun SmtLibProblem.modelValues(): Map<String, SmtValue> =
        reconstructModel(satisfyingAssignment()).values.associate { it.first.name to it.second }

    // Fails when the script would be lowered over its source terms instead.
    private fun export(script: String, unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI): SmtLibProblem =
        assertNotNull(exportOrNull(script, unboundedIntHi))

    private fun exportOrNull(script: String, unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI): SmtLibProblem? =
        exportSmtBitVectors(
            captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never),
            ProblemSettings(),
            ExecutionControl.Never,
            resolveSmtLibSemantics(DEFAULT_UNBOUNDED_INT_LO, unboundedIntHi),
        )
}
