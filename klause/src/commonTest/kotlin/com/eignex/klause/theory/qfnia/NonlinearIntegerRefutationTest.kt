package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NonlinearIntegerRefutationTest {
    @Test
    fun `univariate power equations should refute non powers and out of range roots`() {
        val cases = listOf(
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x x) 2))",
            "(declare-const x Int) (assert (= (* x x) (- 1)))",
            "(declare-const x Int) (assert (and (>= x 0) (= (* x x) 9) (<= x 2)))",
        )

        val unrefuted = cases.filterNot { refute(it).infeasible }

        assertEquals(emptyList(), unrefuted)
    }

    @Test
    fun `univariate even power equations should tighten positive square root bounds`() {
        val result = refute("(declare-const x Int) (assert (and (>= x 0) (= (* x x) 9)))")

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(3), result.lower[0])
        assertEquals(BigFraction.ofLong(3), result.upper[0])
    }

    @Test
    fun `univariate odd power equations should tighten negative cube root bounds`() {
        val result = refute("(declare-const x Int) (assert (= (* x x x) (- 8)))")

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(-2), result.lower[0])
        assertEquals(BigFraction.ofLong(-2), result.upper[0])
    }

    @Test
    fun `factor divisibility should refute impossible integer factor equations`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 2) (<= x 6) (= (* x y) 7)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 2) (= (- (* x y) (* 2 x)) 1)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (= x 0) (= (* x y) 5)))",
        )

        val unrefuted = cases.filterNot { refute(it).infeasible }

        assertEquals(emptyList(), unrefuted)
    }

    @Test
    fun `factor divisibility should bound factors of nonzero constant equations`() {
        val result = refute("(declare-const x Int) (declare-const y Int) (assert (= (* x y) 6))")

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(-6), result.lower[0])
        assertEquals(BigFraction.ofLong(6), result.upper[0])
        assertEquals(BigFraction.ofLong(-6), result.lower[1])
        assertEquals(BigFraction.ofLong(6), result.upper[1])
    }

    @Test
    fun `interval propagation should refute empty integer boxes`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 8) (>= y 1) (<= y 8) (= (* x x) (* 2 (* y y)))))",
            "(declare-const x Int) (assert (and (> (* 2 x) 0) (< x 1)))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 2) (>= y 2) (<= (* x y) 3)))",
        )

        val unrefuted = cases.filterNot { refute(it).infeasible }

        assertEquals(emptyList(), unrefuted)
    }

    @Test
    fun `a divisor of both signs should still bound the other factor`() {
        val result = refute(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 0) (>= y (- 5)) (<= y 5) (>= (* x y) 10)))",
        )

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(2), result.lower[0])
        assertEquals(BigFraction.ofLong(1), result.lower[1])
    }

    @Test
    fun `every factor of a product with powers should be bounded by the others`() {
        val result = refute(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (and (>= x 2) (>= y 1) (>= z 1) (<= (* x x y z) 20)))",
        )

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(4), result.upper[0])
        assertEquals(BigFraction.ofLong(5), result.upper[1])
        assertEquals(BigFraction.ofLong(5), result.upper[2])
    }

    @Test
    fun `region refutation should combine integer tightening with congruence checks`() {
        val problem = integerProblem(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (> (+ (* 2 x) (* 2 y)) 0) (< (+ (* 2 x) (* 2 y)) 2)))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = requireNotNull(PolynomialFormula.normalize(problem.formula, arithmetic).forcedAtoms(arithmetic))

        val refuted = refuteFastNonlinearIntegerRegion(
            atoms, problem.integerCoordinates.toSet(), PolynomialCondition(), arithmetic,
        )

        assertTrue(refuted)
    }

    @Test
    fun `interval propagation should tighten sum of squares bounds`() {
        val result = refute("(declare-const x Int) (declare-const y Int) (assert (<= (+ (* x x) (* y y)) 3))")

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(-1), result.lower[0])
        assertEquals(BigFraction.ofLong(1), result.upper[0])
        assertEquals(BigFraction.ofLong(-1), result.lower[1])
        assertEquals(BigFraction.ofLong(1), result.upper[1])
    }

    @Test
    fun `satisfiable integer and mixed systems should never be refuted`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (* x y) 6))",
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 1) (<= x 5) (= (* x y) 6)))",
            "(declare-const x Int) (declare-const y Int) (assert (and (= (* x x) 9) (<= x 0)))",
            "(declare-const x Int) (declare-const r Real) (assert (= (* x r) 1))",
            "(declare-const x Int) (declare-const y Int) (assert (and (> x y) (> y (- x 2))))",
        )

        val refuted = cases.filter { refute(it).infeasible }

        assertEquals(emptyList(), refuted)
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
            refuteToFixpoint(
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

    @Test
    fun `deferred propagation should reach fixpoint after small bound moves on wide domains`() {
        val result = refute(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 0) (<= x 1000) (>= y 0) (<= y 1000) (<= x y) (<= (* y y) 998001)))",
        )

        assertFalse(result.infeasible)
        assertEquals(BigFraction.ofLong(999), result.upper[0])
        assertEquals(BigFraction.ofLong(999), result.upper[1])
    }

    @Test
    fun `linear integer disequalities should tighten matching domain endpoints`() {
        val remainder = refute("(declare-const r Int) (assert (and (>= r 0) (<= r 1) (not (= r 0))))")

        assertFalse(remainder.infeasible)
        assertEquals(BigFraction.ofLong(1), remainder.lower[0])
        assertEquals(BigFraction.ofLong(1), remainder.upper[0])
    }

    @Test
    fun `product disequalities against zero should exclude zero from factor endpoints`() {
        val product = refute(
            "(declare-const x Int) (declare-const y Int) (assert (and (>= x 0) (>= y 0) (not (= (* x y) 0))))",
        )

        assertFalse(product.infeasible)
        assertEquals(BigFraction.ofLong(1), product.lower[0])
        assertEquals(BigFraction.ofLong(1), product.lower[1])
    }

    @Test
    fun `univariate power disequalities should exclude matching exact root endpoints`() {
        val square = refute("(declare-const x Int) (assert (and (>= x (- 1)) (<= x 1) (not (= (* x x) 1))))")

        assertFalse(square.infeasible)
        assertEquals(BigFraction.ofLong(0), square.lower[0])
        assertEquals(BigFraction.ofLong(0), square.upper[0])
    }

    @Test
    fun `pure integer disequalities should refute contradictory fixed zero expressions`() {
        val unsatCases = listOf(
            "(declare-const x Int) (assert (and (>= x 3) (<= x 3) (not (= x 3))))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 2) (<= x 2) (>= y 2) (<= y 2) (not (= (- x y) 0))))",
            "(declare-const x Int) (assert (and (>= x 0) (<= x 1) (not (= x 0)) (not (= x 1))))",
        )

        val unrefuted = unsatCases.filterNot { refute(it).infeasible }

        assertEquals(emptyList(), unrefuted)
    }

    private fun refute(
        smt: String,
        condition: PolynomialCondition = PolynomialCondition(),
    ): NonlinearIntegerRefutation {
        val problem = integerProblem(smt)
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(problem.formula, arithmetic)
        val atoms = requireNotNull(formula.forcedAtoms(arithmetic))
        return refuteToFixpoint(atoms, problem.integerCoordinates.toSet(), condition, arithmetic)
    }

    private fun refuteToFixpoint(
        atoms: List<PolynomialAtom>,
        integerCoordinates: Set<Int>,
        condition: PolynomialCondition,
        arithmetic: PolynomialArithmetic,
    ): NonlinearIntegerRefutation {
        val refuter = NonlinearIntegerRefuter.prepare(atoms, integerCoordinates, condition, arithmetic)
        var infeasible: Boolean? = null
        while (infeasible == null) infeasible = refuter.step()
        return if (infeasible) NonlinearIntegerRefutation(infeasible = true) else refuter.drainTightened()
    }
}
