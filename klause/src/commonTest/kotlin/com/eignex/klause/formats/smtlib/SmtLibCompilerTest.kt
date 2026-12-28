package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibCompilerTest {
    @Test
    fun `a duplicate declaration should be rejected`() {
        val error = assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-const x Int) (declare-const x Bool)")
        }

        assertTrue("'x'" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `a malformed ite should report a format error`() {
        val error = assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-const x Int) (assert (= x (ite true 1)))")
        }

        assertTrue("ite" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `a macro should reject unsupported parameter sorts`() {
        val error = assertFailsWith<UnsupportedSmtException> {
            admitSmt("(define-fun f ((x BitVec)) Int x)")
        }

        assertTrue("'BitVec'" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `a let-bound distinct should reject equal values`() {
        val parsed = admitSmt(
            """
                (set-logic QF_LIA)
                (declare-fun x () Int)
                (declare-fun y () Int)
                (assert (= x 0))
                (assert (= y 0))
                (assert (let ((distinct-values (distinct x y))) distinct-values))
                (check-sat)
            """.trimIndent(),
            unboundedIntLo = -1,
            unboundedIntHi = 1,
        )

        assertIs<SolveResult.Unsat>(BacktrackSolver(parsed.model.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }
}
