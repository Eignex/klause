package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NonlinearIntegerRefutationTest {
    @Test
    fun `univariate power equations should refute non powers and tighten exact roots`() {
        val impossible = listOf(
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x x) 2))",
            "(declare-const x Int) (assert (= (* x x) (- 1)))",
            "(declare-const x Int) (assert (and (>= x 0) (= (* x x) 9) (<= x 2)))",
        )
        for (smt in impossible) {
            assertTrue(refute(smt).infeasible, smt)
        }

        val squareRoot = refute("(declare-const x Int) (assert (and (>= x 0) (= (* x x) 9)))")
        assertFalse(squareRoot.infeasible)
        assertEquals(bigIntOf(3), squareRoot.lower[0])
        assertEquals(bigIntOf(3), squareRoot.upper[0])

        val cubeRoot = refute("(declare-const x Int) (assert (= (* x x x) (- 8)))")
        assertFalse(cubeRoot.infeasible)
        assertEquals(bigIntOf(-2), cubeRoot.lower[0])
        assertEquals(bigIntOf(-2), cubeRoot.upper[0])
    }

    @Test
    fun `factor divisibility should bound and refute impossible integer factor equations`() {
        val impossible = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 2) (<= x 6) (= (* x y) 7)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 2) (= (- (* x y) (* 2 x)) 1)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (= x 0) (= (* x y) 5)))",
        )
        for (smt in impossible) {
            assertTrue(refute(smt).infeasible, smt)
        }

        val bounded = refute("(declare-const x Int) (declare-const y Int) (assert (= (* x y) 6))")
        assertFalse(bounded.infeasible)
        assertEquals(bigIntOf(-6), bounded.lower[0])
        assertEquals(bigIntOf(6), bounded.upper[0])
        assertEquals(bigIntOf(-6), bounded.lower[1])
        assertEquals(bigIntOf(6), bounded.upper[1])
    }

    @Test
    fun `interval propagation should tighten nonlinear bounds and refute empty integer boxes`() {
        val impossible = listOf(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 8) (>= y 1) (<= y 8) (= (* x x) (* 2 (* y y)))))",
            "(declare-const x Int) (assert (and (> (* 2 x) 0) (< x 1)))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 2) (>= y 2) (<= (* x y) 3)))",
        )
        for (smt in impossible) {
            assertTrue(refute(smt).infeasible, smt)
        }

        val regionProblem = integerProblem(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (> (+ (* 2 x) (* 2 y)) 0) (< (+ (* 2 x) (* 2 y)) 2)))",
        )
        val regionArith = PolynomialArithmetic()
        val regionFormula = PolynomialFormula.normalize(regionProblem.formula, regionArith)
        val regionAtoms = requireNotNull(regionFormula.forcedAtoms(regionArith))
        assertTrue(
            refuteFastNonlinearIntegerRegion(
                regionAtoms, regionProblem.integerCoordinates.toSet(), PolynomialCondition(), regionArith,
            ),
        )

        val sumSquares = refute("(declare-const x Int) (declare-const y Int) (assert (<= (+ (* x x) (* y y)) 3))")
        assertFalse(sumSquares.infeasible)
        assertEquals(bigIntOf(-1), sumSquares.lower[0])
        assertEquals(bigIntOf(1), sumSquares.upper[0])
        assertEquals(bigIntOf(-1), sumSquares.lower[1])
        assertEquals(bigIntOf(1), sumSquares.upper[1])
    }

    @Test
    fun `satisfiable integer and mixed systems should never be refuted`() {
        val satisfiable = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (* x y) 6))",
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 1) (<= x 5) (= (* x y) 6)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (= (* x x) 9) (<= x 0)))",
            "(declare-const x Int) (declare-const r Real) (assert (= (* x r) 1))",
            "(declare-const x Int) (declare-const y Int) (assert (and (> x y) (> y (- x 2))))",
        )
        for (smt in satisfiable) {
            assertFalse(refute(smt).infeasible, smt)
        }
    }

    @Test
    fun `cheap nonlinear integer refutation should honor cancellation`() {
        val problem = integerProblem(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 8) (>= y 1) (<= y 8) (= (* x x) (* 2 (* y y)))))",
        )
        val formula = PolynomialFormula.normalize(problem.formula, PolynomialArithmetic())
        val atoms = requireNotNull(formula.forcedAtoms(PolynomialArithmetic()))
        var polls = 0
        val cancelled = PolynomialArithmetic(ExecutionControl { ++polls >= 3 })

        assertFailsWith<PolynomialInterrupted> {
            refuteAndTightenNonlinearIntegers(
                atoms, problem.integerCoordinates.toSet(), PolynomialCondition(), cancelled,
            )
        }
    }

    @Test
    fun `resumable refuter should visit every atom in large conjunctions without dropping pending work`() {
        val decls = (0 until 300).joinToString(" ") { "(declare-const x$it Int)" }
        val padding = (0 until 298).joinToString(" ") { "(>= x$it 0)" }
        val script = "$decls (assert (and $padding (>= x298 2) (<= x298 6) (= (* x298 x299) 7)))"
        val problem = integerProblem(script)
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(problem.formula, arithmetic)
        val atoms = requireNotNull(formula.forcedAtoms(arithmetic))

        val refuter = NonlinearIntegerRefuter.prepare(
            atoms, problem.integerCoordinates.toSet(), PolynomialCondition(), arithmetic,
        )
        var steps = 0
        var verdict: Boolean? = null
        while (verdict == null) {
            verdict = refuter.step()
            steps++
        }
        assertTrue(steps > 256)
        assertTrue(verdict)
    }

    private fun refute(
        smt: String,
        condition: PolynomialCondition = PolynomialCondition(),
    ): NonlinearIntegerRefutation {
        val problem = integerProblem(smt)
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(problem.formula, arithmetic)
        val atoms = requireNotNull(formula.forcedAtoms(arithmetic))
        return refuteAndTightenNonlinearIntegers(atoms, problem.integerCoordinates.toSet(), condition, arithmetic)
    }
}
