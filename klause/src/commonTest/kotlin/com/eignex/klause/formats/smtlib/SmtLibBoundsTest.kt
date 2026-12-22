package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.pipelineRoute
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtLibBoundsTest {
    @Test
    fun `bounds should decline products outside the signed integer range`() {
        for ((coefficient, value) in listOf(-1L to Long.MIN_VALUE, Long.MIN_VALUE to -1L)) {
            val result = mulAdd(0L, coefficient, value)

            assertNull(result)
        }
    }

    @Test
    fun `private quotient coordinates should retain their declared open bounds during inference`() {
        val original = captureSmtSource(SExprReader("(declare-const x Int)").readAll(), ExecutionControl.Never)
        val commands = SExprReader("(declare-const x Int) (declare-const quotient Int) " +
            "(assert (= x 1)) (assert (= (+ (* 16 quotient) x) 241))").readAll()
        val source = lowerSmtReduction(original.copy(commands = commands), 0, 2, ProblemSettings(),
            ExecutionControl.Never, resolveSmtLibSemantics(0, 2))

        val assignment = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source.model)
            .solve(BacktrackParams(randomSeed = 0L))).assignment

        assertEquals("15", assignment.intValue(source.encodingIntVarNames.getValue("quotient")))
        assertEquals(setOf("x"), source.intVarNames.keys)
    }

    @Test
    fun `source integer endpoint overrides should remain premises during inference`() {
        val source = admitSmt("(declare-const x Int) (assert (= x 3))", unboundedIntLo = 0, unboundedIntHi = 2)

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `preparation should close products and powers through affine operands`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= 1 x 3)) (assert (= y (+ x 1))) (assert (>= (^ (+ (* y x) 1) 2) 1))",
        )
        val y = source.intVarNames.getValue("y")

        val route = assertIs<SourceProblemRoute.Finite>(source.model.pipelineRoute())

        assertEquals(2L, route.problem.intBounds.lower(y))
        assertEquals(4L, route.problem.intBounds.upper(y))
        assertTrue(source.model.intBounds.isOpenUpper(y))
    }

    @Test
    fun `failed bound inference inside a let body should not leak shadowed bindings`() {
        val cases = listOf(
            "real body" to "(declare-const x Int) (assert (= (let ((x 1)) 0.0) 0.0)) (assert (= x 2))",
            "nonlinear body" to
                "(declare-const x Int) (declare-const y Int) (assert (= (let ((x 1)) (* y y)) 4)) (assert (= x 2))",
            "disjunction real body" to
                "(declare-const x Int) (assert (or (= (let ((x 1)) 0.0) 0.0) (= x 3))) (assert (= x 2))",
        )
        for ((label, smt) in cases) {
            val source = admitSmt(smt)

            val assignment = assertIs<OpenTheoryResult.Sat>(
                BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L)),
                label,
            ).assignment

            assertEquals("2", assignment.intValue(source.intVarNames.getValue("x")), label)
        }
    }

    @Test
    fun `nullary macros and side effecting let bindings should not allocate during bound inference`() {
        val cases = listOf(
            Triple(
                "nullary abs equality",
                "(declare-const x Int) (define-fun y () Int (abs x)) (assert (= y 1))",
                setOf("-1", "1"),
            ),
            Triple(
                "nullary abs disjunction",
                "(declare-const x Int) (define-fun y () Int (abs x)) (assert (or (= y 1) (= y 2)))",
                setOf("-2", "-1", "1", "2"),
            ),
            Triple(
                "boolean let binding in equality",
                "(declare-const x Int) (assert (= (let ((b (= x 1))) x) 2))",
                setOf("2"),
            ),
        )
        for ((label, smt, expected) in cases) {
            val source = admitSmt(smt)

            val assignment = assertIs<OpenTheoryResult.Sat>(
                BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L)),
                label,
            ).assignment

            assertTrue(assignment.intValue(source.intVarNames.getValue("x")) in expected, label)
        }
    }
}
