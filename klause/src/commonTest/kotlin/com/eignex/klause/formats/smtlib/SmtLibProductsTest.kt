package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SmtLibProductsTest {
    @Test
    fun `a hidden product should keep its open operands beside a declared objective`() {
        val declarations = "(declare-const |left side| Int) (declare-const y Int) " +
            "(define-fun times ((p Int) (q Int)) Int (* p q)) "
        for (term in listOf("(let ((v |left side|)) (* v y))", "(times |left side| y)")) {
            val parsed = admitSmt(declarations +
                "(assert (= $term 6)) (maximize (+ 7 (* 2 |left side|)))")

            val product = parsed.model.factors.filterIsInstance<Product>().single()
            val x = parsed.intVarNames.getValue("|left side|")
            val y = parsed.intVarNames.getValue("y")
            assertEquals(setOf(x, y), setOf(product.a, product.b))
            assertTrue(parsed.model.intBounds.isOpenUpper(product.result))
            assertEquals(ObjectiveSense.MAXIMIZE, parsed.sense)
            val objective = assertNotNull(parsed.objective)
            assertEquals(2L, objective.intCoefficients[x])
            assertEquals(0L, objective.intCoefficients[product.result])
        }
    }

    @Test
    fun `scalar factors and trivial powers should not create nonlinear coordinates`() {
        for (term in listOf("(* 3 x)", "(* x 3)", "(^ x 0)", "(^ x 1)")) {
            val parsed = admitSmt("(declare-const x Int) (assert (= $term 1))")

            assertEquals(1, parsed.model.numIntVars)
            assertTrue(parsed.model.factors.none { it is Product || it is Power })
        }
    }

    @Test
    fun `bounded product lowering should preserve the complete source solution set`() {
        val parsed = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (<= 1 x 3) (<= 1 y 3) (= (* x y) 6)))",
        )

        val values = BacktrackSolver(parsed.model.bake()).enumerate(BacktrackParams(
            randomSeed = 0L,
            maxDecisions = 100,
        )).map { sample ->
            sample.intValue(parsed.intVarNames.getValue("x")) to sample.intValue(parsed.intVarNames.getValue("y"))
        }.toSet()

        assertEquals(setOf(2L to 3L, 3L to 2L), values)
    }

    @Test
    fun `bounded integer real products should use the shared mixed product factor`() {
        val parsed = admitSmt(
            "(declare-const x Int) (declare-const y Real) " +
                "(assert (and (<= 1 x 3) (= (* (to_real x) y) 6)))",
        )

        assertTrue(parsed.model.factors.any { it is Product && it.isMixed })
    }

    @Test
    fun `bounded powers should retain one native relation`() {
        val parsed = admitSmt("(declare-const x Int) (assert (and (<= 0 x 2) (= (^ x 4) 16)))")

        assertEquals(4, parsed.model.factors.filterIsInstance<Power>().single().exponent)
        assertTrue(parsed.model.factors.none { it is Product })
    }

    @Test
    fun `compound operand range checks should preserve sign reversal beyond word bounds`() {
        val source = "(declare-const x Int) (declare-const y Int) " +
            "(assert (= x (- 9223372036854775808))) (assert (<= 1 y 2)) " +
            "(assert (= (* (+ (- x) 1) y) 1))"

        val result = BacktrackSolver.source(admitSmt(source).model).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `an unrestricted square should reconstruct its signed root`() {
        val source = admitSmt("(declare-const x Int) (assert (= (* x x) 4))")

        val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

        val x = assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(source.intVarNames.getValue("x"))
        assertTrue(x == "2" || x == "-2")
    }

    @Test
    fun `word overflowing products should retain exact source coordinates`() {
        val sources = listOf(
            "(declare-const x Int) (assert (and (<= 3037000500 x 3037000501) (= (* x x) 1)))",
            "(declare-const x Int) (declare-const y Real) (assert (= x 9007199254740993)) " +
                "(assert (= (* (to_real x) y) 1))",
        )

        for (source in sources) {
            val captured = admitSmt(source)

            assertIs<NonlinearIntegerProblem>(captured.source.originalSource)
        }
    }
}
