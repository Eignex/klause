package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtLibPowersTest {
    @Test
    fun `lexical and bounded powers should agree with original signed roots`() {
        val bounded = admitSmt(
            "(declare-const x Int) " +
                "(assert (and (<= (- 3) x 3) (= (^ x 4) 16)))",
        )
        val lexical = admitSmt(
            "(declare-const x Int) (define-fun fourth ((y Int)) Int (^ y 4)) " +
                "(assert (and (<= (- 3) x 3) (= (fourth x) 16)))",
        )
        assertEquals(4, bounded.model.factors.filterIsInstance<Power>().single().exponent)
        val finite = BacktrackSolver(bounded.model.bake()).enumerate(BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 50,
        ))
            .map { it.intValue(0).toString() }.toSet()

        val lexicalRoots = BacktrackSolver(lexical.model.bake()).enumerate(BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 50,
        ))
            .map { it.intValue(0).toString() }.toSet()

        assertEquals(setOf("-2", "2"), finite)
        assertEquals(finite, lexicalRoots)
    }

    @Test
    fun `wide fixed integer powers should preserve arbitrary precision source values`() {
        val source = admitSmt(
            "(declare-const x Int) (assert (= x 100000000000000000000)) " +
                "(assert (= (^ x 2) 10000000000000000000000000000000000000000))",
        )

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertEquals("100000000000000000000", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `a power beyond signed word range after affine closure should retain its exact witness`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (= y 3037000499)) (assert (= x (+ y 1))) (assert (> (^ x 2) 0))",
        )

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertEquals("3037000500", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `constant and identity powers should retain their linear admission`() {
        for (expression in listOf("(^ x 0)", "(^ 2 3)", "(^ (^ 2 3) 1)")) {
            val source = "(declare-const x Int) (assert (= $expression $expression))"

            assertIs<Problem>((admitSmt(source)).source.originalSource)
        }
    }
}
