package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

// Polynomial powers whose exponent has a value only by what other assertions say, in scripts that hold a theory.
class SmtRootConsequencesTest {
    @Test
    fun `an exponent should use the value determined by later assertions`() {
        val cases = listOf(
            "(ite p n 3)" to "(assert p) (assert (= n 2))",
            "(ite (< n 1) 2 3)" to "(assert (= n 0))",
            "(select a n)" to "(assert (= a (store b 0 2))) (assert (= n 0))",
            "(f n)" to "(assert (= (f 0) 2)) (assert (= n 0))",
            "(* n m)" to "(assert (= n 2)) (assert (= m 1))",
            "(to_int r)" to "(assert (= r 2.5))",
        )
        for ((exponent, premises) in cases) assertExponentIsTwo(exponent, premises)
    }

    @Test
    fun `a power without a fixed exponent should be rejected by its operator`() {
        val failure = assertFailsWith<UnsupportedSmtException> {
            admitSmt("$DECLARATIONS (assert (= (f (^ x n)) 9)) (assert (<= 1 n 2))")
        }

        assertTrue("'^'" in failure.message.orEmpty())
    }

    @Test
    fun `a polynomial power with a negative exponent should be rejected by its exponent`() {
        val failure = assertFailsWith<UnsupportedSmtException> {
            admitSmt("$DECLARATIONS (assert (= (f (^ x (- 3))) 9))")
        }

        assertTrue("-3" in failure.message.orEmpty())
    }

    // The square of 3 is the only value that keeps the script from having a model.
    private fun assertExponentIsTwo(exponent: String, premises: String) {
        assertSolves<OpenTheoryResult.Unsat>(
            "$DECLARATIONS (assert (= x 3)) (assert (distinct (^ x $exponent) 9)) $premises",
        )
    }

    private companion object {
        const val DECLARATIONS = "(declare-fun f (Int) Int) (declare-const a (Array Int Int)) " +
            "(declare-const b (Array Int Int)) (declare-const p Bool) (declare-const x Int) (declare-const n Int) " +
            "(declare-const m Int) (declare-const r Real)"
    }
}
