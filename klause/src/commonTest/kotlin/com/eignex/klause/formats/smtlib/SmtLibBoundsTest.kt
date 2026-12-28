package com.eignex.klause.formats.smtlib

import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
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
    fun `preparation should close products and powers through affine operands`() {
        val source = admitAssertions("(<= 1 x 3)", "(= y (+ x 1))", "(>= (^ (+ (* y x) 1) 2) 1)", ints = "x y")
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

            val assignment = source.satisfyingAssignment(label)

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

            val assignment = source.satisfyingAssignment(label)

            assertTrue(assignment.intValue(source.intVarNames.getValue("x")) in expected, label)
        }
    }
}
