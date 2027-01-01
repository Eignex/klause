package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.complete
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class NonlinearIntegerCongruenceTest {
    @Test
    fun `gcd divisibility should refute integer equations whose content misses the constant`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (* 2 (* x x)) (+ (* 2 (* y y)) 1)))",
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (= (+ (* 6 x y) (* 9 z z z)) 4))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (= (+ (* 1208925819614629174706176 x) (* 1099511627776 y)) 1))",
        )
        for (smt in cases) {
            assertTrue(refutes(smt), smt)
        }
    }

    @Test
    fun `modular solvability should refute impossible polynomial congruences`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 4 y)) 2))",
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* 2 x x) (* 8 y)) 4))",
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (* x x) (* y y)) 3))",
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (= (+ (* x x) (* y y) (* z z)) 7))",
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x x) (* 9 y)) 2))",
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 37 y)) 2))",
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (* x x) x (- (* 2 y))) 1))",
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (* (/ 1 2) x x) (* (/ 1 2) y y)) (/ 3 2)))",
        )
        for (smt in cases) {
            assertTrue(refutes(smt), smt)
        }
    }

    @Test
    fun `coupled modular systems should refute parity and residue contradictions across equations`() {
        val cases = listOf(
            "(declare-const k Int) (declare-const q Int) " +
                "(assert (= (* (+ (* 2 k) 1) (+ (* 2 k) 1)) (+ (* 8 q) 5)))",
            "(declare-const x Int) (declare-const y Int) (declare-const a Int) (declare-const b Int) " +
                "(declare-const c Int) " +
                "(assert (and (= x (+ (* 2 a) 1)) (= y (+ (* 2 b) 1)) (= (* x y) (* 2 c))))",
            "(declare-const t Int) (declare-const x Int) (declare-const y Int) " +
                "(assert (and (= t (* x x)) (= t (+ (* 4 y) 2))))",
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) (declare-const w Int) " +
                "(assert (and (= (+ (* x x) (* y y)) (+ (* 4 z) 1)) (= (- x y) (* 2 w))))",
        )
        for (smt in cases) {
            assertTrue(refutes(smt), smt)
        }
    }

    @Test
    fun `squeezed pure integer inequalities should derive exact modular contradictions`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (> (+ (* 2 x) (* 2 y)) 0) (< (+ (* 2 x) (* 2 y)) 2)))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (> (- (* x x) (* 4 y)) 1) (< (- (* x x) (* 4 y)) 3)))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= (- (* x x) (* 4 y)) 2) (<= (- (* x x) (* 4 y)) 3)))",
        )
        for (smt in cases) {
            assertTrue(refutes(smt), smt)
        }
    }

    @Test
    fun `bounded disequalities should force parity and refute modular contradictions`() {
        val cases = listOf(
            "(declare-const b Int) (declare-const p Int) (declare-const d Int) " +
                "(declare-const qp Int) (declare-const qd Int) (declare-const rd Int) " +
                "(assert (and (= p (* 2 qp)) (= d (+ (* 2 qd) rd)) (>= rd 0) (<= rd 1) " +
                "(not (= rd 0)) (= (* b p) d)))",
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (and (>= (+ (* 2 x) y) 0) (<= (+ (* 2 x) y) 1) " +
                "(not (= (+ (* 2 x) y) 0)) (= y (* 2 z))))",
        )
        for (smt in cases) {
            assertTrue(refutes(smt), smt)
        }
    }

    @Test
    fun `bounded disequalities should not refute satisfiable parity systems`() {
        val sat = "(declare-const b Int) (declare-const p Int) (declare-const d Int) " +
            "(declare-const qp Int) (declare-const qd Int) (declare-const rd Int) " +
            "(assert (and (= p (+ (* 2 qp) 1)) (= d (+ (* 2 qd) rd)) (>= rd 0) (<= rd 1) " +
            "(not (= rd 0)) (= (* b p) d)))"

        assertFalse(refutes(sat))
    }

    @Test
    fun `conditioned integer windows should restrict modular domains soundly`() {
        val smt = "(declare-const x Int) (declare-const y Int) (declare-const r Int) " +
            "(assert (= (- (* x x) (* 4 y) (* 2 r)) 2))"
        val fixedZero = PolynomialCondition(lower = mapOf(2 to BigFraction.ZERO), upper = mapOf(2 to BigFraction.ZERO))
        val fixedOne = PolynomialCondition(lower = mapOf(2 to BigFraction.ONE), upper = mapOf(2 to BigFraction.ONE))

        assertTrue(refutes(smt, fixedZero))
        assertFalse(refutes(smt, fixedOne))
    }

    @Test
    fun `satisfiable integer and mixed real equations should never be refuted`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 4 y)) 1))",
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (* x x) (* y y)) 5))",
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 2 y y)) 1))",
            "(declare-const x Int) (declare-const r Real) (assert (= (+ (* 2 x) r) 1))",
            "(declare-const x Int) (declare-const r Real) (assert (= (+ (* x x) (* r r)) 3))",
        )
        for (smt in cases) {
            assertFalse(refutes(smt), smt)
        }
    }

    @Test
    fun `formula congruence simplification should eliminate impossible disjuncts and preserve satisfiable ones`() {
        val arithmetic = PolynomialArithmetic()
        val impossible = integerProblem(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (or (= (+ (* x x) (* y y)) 3) (= (- (* x x) (* 4 y)) 2)))",
        )
        val impossibleNorm = PolynomialFormula.normalize(impossible.formula, arithmetic)
        val simplifiedUnsat = prepareFormulaCongruenceSimplification(
            impossibleNorm, impossible.integerCoordinates.toSet(), PolynomialCondition(), arithmetic,
        ).complete()
        assertNull(simplifiedUnsat.forcedAtoms(arithmetic))

        val mixedDisjunct = integerProblem(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (or (= (- (* x x) (* 4 y)) 2) (and (= x 2) (= y 1))))",
        )
        val mixedNorm = PolynomialFormula.normalize(mixedDisjunct.formula, arithmetic)
        val simplifiedSat = prepareFormulaCongruenceSimplification(
            mixedNorm, mixedDisjunct.integerCoordinates.toSet(), PolynomialCondition(), arithmetic,
        ).complete()
        assertNotSame(mixedNorm, simplifiedSat)
        assertNotNull(simplifiedSat.forcedAtoms(arithmetic))

        val realMix = integerProblem(
            "(declare-const x Int) (declare-const r Real) " +
                "(assert (or (= (+ (* x x) (* r r)) 3) (= x 1)))",
        )
        val realNorm = PolynomialFormula.normalize(realMix.formula, arithmetic)
        val untouched = prepareFormulaCongruenceSimplification(
            realNorm, realMix.integerCoordinates.toSet(), PolynomialCondition(), arithmetic,
        ).complete()
        assertSame(realNorm, untouched)
    }

    @Test
    fun `congruence refutation should yield cooperatively and honor cancellation`() {
        val problem = integerProblem(
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 4 y)) 2))",
        )
        val formula = PolynomialFormula.normalize(problem.formula, PolynomialArithmetic())
        val atoms = requireNotNull(formula.forcedAtoms(PolynomialArithmetic()))
        val ints = problem.integerCoordinates.toSet()

        val cursor = prepareIntegerCongruenceRefutation(atoms, ints, PolynomialCondition(), PolynomialArithmetic())
        var pauses = 0
        var verdict: Boolean? = null
        while (verdict == null) {
            verdict = cursor.next()
            if (verdict == null) pauses++
        }
        assertTrue(pauses > 0)
        assertTrue(verdict)

        var polls = 0
        val cancelled = PolynomialArithmetic(ExecutionControl { ++polls >= 3 })
        assertFailsWith<PolynomialInterrupted> {
            prepareIntegerCongruenceRefutation(atoms, ints, PolynomialCondition(), cancelled).complete()
        }
    }

    private fun refutes(smt: String, condition: PolynomialCondition = PolynomialCondition()): Boolean {
        val problem = integerProblem(smt)
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(problem.formula, arithmetic)
        val atoms = requireNotNull(formula.forcedAtoms(arithmetic))
        return prepareIntegerCongruenceRefutation(atoms, problem.integerCoordinates.toSet(), condition, arithmetic)
            .complete()
    }
}
