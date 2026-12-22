package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SmtLibEvalTest {
    @Test
    fun `recursive helpers should be rejected before body expansion`() {
        for (source in listOf(
            "(define-fun value () Int value) (assert (= value 1))",
            "(define-fun value ((n Int)) Int (value n)) (assert (= (value 1) 1))",
        )) {
            assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
        }
    }

    @Test
    fun `helpers should reject arguments outside their declared sorts even when unused`() {
        for ((sort, argument) in listOf("Real" to "false", "Int" to "1.5", "Bool" to "1")) {
            val source = "(define-fun accepts ((p $sort)) Bool true) (assert (accepts $argument))"

            assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
        }
    }

    @Test
    fun `real helper parameters should promote integer arguments before evaluating the body`() {
        val source = admitSmt(
            "(declare-const x Real) (define-fun half ((p Real)) Real (/ p 2.0)) " +
                "(assert (= x (half 3))) (assert (= x 1.5))",
        )

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Sat>(result)
    }

    @Test
    fun `helper arguments should use the caller while free names use declarations`() {
        val source = admitSmt(
            """
                (declare-const x Int)
                (define-fun f ((p Int)) Int (+ x p))
                (assert (= x 1))
                (assert (let ((x 2)) (= (+ (f x) x) 5)))
            """.trimIndent(),
        )

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Sat>(result)
    }

    @Test
    fun `zero arity real helpers should exclude caller bindings`() {
        val source = admitSmt(
            """
                (declare-const x Real)
                (define-fun value () Real x)
                (assert (= x 1.0))
                (assert (let ((x 2.0)) (= value 1.0)))
            """.trimIndent(),
        )

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Sat>(result)
    }

    @Test
    fun `local let bindings should use their own sorts when shadowing helper names`() {
        for (text in listOf(
            "(define-fun value () Int 3) (assert (let ((value false)) (= value false)))",
            "(define-fun value () Bool true) (assert (let ((value 1.5)) (= value 1.5)))",
        )) {
            val source = admitSmt(text)

            val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

            assertIs<OpenTheoryResult.Sat>(result)
        }
    }
}
