package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

// Polynomial powers whose exponent has a value only by what other assertions say, in scripts that hold a theory.
class SmtRootConsequencesTest {
    @Test
    fun `an exponent should follow the choice that a later assertion settles`() {
        assertExponentIsTwo("(ite p 2 3)", "(assert p)")
    }

    @Test
    fun `an exponent should be the number that a later assertion gives to the chosen term`() {
        assertExponentIsTwo("(ite p n 3)", "(assert p) (assert (= n 2))")
    }

    @Test
    fun `an exponent should follow a comparison of known numbers`() {
        assertExponentIsTwo("(ite (< n 1) 2 3)", "(assert (= n 0))")
    }

    @Test
    fun `an exponent should be the element of an array that is defined later`() {
        assertExponentIsTwo("(select a n)", "(assert (= a (store b 0 2))) (assert (= n 0))")
    }

    @Test
    fun `an exponent should be the result for an equal argument`() {
        assertExponentIsTwo("(f n)", "(assert (= (f 0) 2)) (assert (= n 0))")
    }

    @Test
    fun `an exponent should be the product of numbers known later`() {
        assertExponentIsTwo("(* n m)", "(assert (= n 2)) (assert (= m 1))")
    }

    @Test
    fun `an exponent should be rounded from a number known later`() {
        assertExponentIsTwo("(to_int r)", "(assert (= r 2.5))")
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
