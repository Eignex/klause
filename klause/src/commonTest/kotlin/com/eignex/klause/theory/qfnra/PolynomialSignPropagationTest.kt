package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.complete
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialSignPropagationTest {
    @Test
    fun `new restrictions revisit existing adjacent predicates`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) " +
                "(assert (< (* x y) 0)) (assert (> x 0)) (assert (>= y 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        for (atom in atoms.dropLast(1)) {
            propagation.prepare(listOf(atom)).asSequence().filterNotNull().single()
        }

        val conflict = propagation.prepare(atoms.takeLast(1)).asSequence().filterNotNull().single()

        assertTrue(conflict)
    }

    @Test
    fun `appended weak predicates retain their zero fiber`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (>= x 0)) (assert (= (* x x) 0)) (assert (= x 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        for (atom in atoms.dropLast(1)) {
            propagation.prepare(listOf(atom)).asSequence().filterNotNull().single()
        }

        val conflict = propagation.prepare(atoms.takeLast(1)).asSequence().filterNotNull().single()

        assertFalse(conflict)
    }

    @Test
    fun `nonpositive even power outputs retain their zero fiber`() {
        val source = unprobedSource("(assert (= x1 (* x0 x0))) (assert (<= x1 0)) (assert (= x0 0))")

        val witness = source.satisfyingAssignment()

        val algebraic = AlgebraicArithmetic()
        assertEquals(0, algebraic.sign(witness.realValue(0)))
        assertEquals(0, algebraic.sign(witness.realValue(1)))
    }

    @Test
    fun `opposite signed terms can cancel in a required zero`() {
        val source = unprobedSource("(assert (> x0 0)) (assert (< x1 0)) (assert (= x2 (+ x0 x1))) (assert (= x2 0))")

        val witness = source.satisfyingAssignment()

        val algebraic = AlgebraicArithmetic()
        assertTrue(algebraic.sign(witness.realValue(0)) > 0)
        assertTrue(algebraic.sign(witness.realValue(1)) < 0)
        assertEquals(0, algebraic.sign(algebraic.add(witness.realValue(0), witness.realValue(1))))
    }

    @Test
    fun `negative coefficients retain even power contradiction direction`() {
        val source = unprobedSource("(assert (< x0 0)) (assert (= x1 (- (* x0 x0)))) (assert (>= x1 0))")

        val result = source.solve(QfNraParams(maximumWork = 50_000))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `a sign refuted region leaves a feasible Boolean alternative`() {
        val source = unprobedSource("(assert (or (and (> x0 0) (= x1 (* x0 x0)) (< x1 0)) (and (= x0 0) (= x1 0))))")

        val witness = source.satisfyingAssignment()

        val algebraic = AlgebraicArithmetic()
        assertEquals(0, algebraic.sign(witness.realValue(0)))
        assertEquals(0, algebraic.sign(witness.realValue(1)))
    }

    @Test
    fun `interruption during sign propagation withholds the refutation`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (> x 0)) (assert (= (* x x) 0))")
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        var stopped = false
        val interrupted = PolynomialArithmetic(ExecutionControl { stopped })
        val pending = preparePolynomialSignRefutation(atoms, source.realCount, interrupted)
        repeat(3) { assertNull(pending.next()) }

        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
    }

    @Test
    fun `restoring a checkpoint undoes narrowed domains and popped constraints`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) " +
                "(assert (> x 0)) (assert (= y (* x x))) (assert (< y 0)) (assert (> y 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        assertFalse(propagation.prepare(listOf(atoms[0])).asSequence().filterNotNull().single())
        val mark = propagation.checkpoint()

        assertFalse(propagation.prepare(listOf(atoms[1])).asSequence().filterNotNull().single())
        assertEquals(true, propagation.domains().truth(atoms[3], arithmetic))

        propagation.restore(mark)

        assertEquals(true, propagation.domains().truth(atoms[0], arithmetic))
        assertNull(propagation.domains().truth(atoms[3], arithmetic))
        assertFalse(propagation.prepare(listOf(atoms[2])).asSequence().filterNotNull().single())
    }

    @Test
    fun `restoring after a sign conflict retains prefix domains for later extensions`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const z Real) " +
                "(assert (> x 0)) (assert (= y (* x x))) (assert (< y 0)) " +
                "(assert (= z (* y y))) (assert (< z 0)) (assert (> z 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        assertFalse(propagation.prepare(atoms.subList(0, 2)).asSequence().filterNotNull().single())
        val mark = propagation.checkpoint()

        assertTrue(propagation.prepare(listOf(atoms[2])).asSequence().filterNotNull().single())
        propagation.restore(mark)

        assertTrue(propagation.prepare(atoms.subList(3, 5)).asSequence().filterNotNull().single())
        propagation.restore(mark)
        assertFalse(propagation.prepare(listOf(atoms[5])).asSequence().filterNotNull().single())
    }

    @Test
    fun `conflict core excludes unrelated consistent sign predicates`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const z0 Real) (declare-const z1 Real) " +
                "(assert (> z0 0)) (assert (> z1 0)) (assert (> x 0)) (assert (= y (* x x))) (assert (< y 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val atoms = source.conjunctiveAtoms(arithmetic)
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        val tags = IntArray(atoms.size) { 100 + it }

        assertTrue(propagation.prepare(atoms, tags).asSequence().filterNotNull().single())
        assertEquals(setOf(102, 103, 104), propagation.conflictCoreTags().toSet())
    }

    @Test
    fun `strict source signs refute incompatible polynomial signs`() {
        for ((assertions, expected) in listOf(
            "(> x 0) (> y 0) (= (+ (* x x y) (* x y y)) 0)" to true,
            "(< x 0) (< y 0) (< (* x y) 0)" to true,
            "(< x 0) (> y 0) (>= (* x y) 0)" to true,
            "(distinct x 0) (= (* x x) 0)" to true,
            "(>= x 0) (= (* x x) 0)" to false,
            "(<= x 0) (= (* x x) 0)" to false,
            "(= x 0) (> (* x y) 0)" to true,
            "(= x 0) (= (* x y) 0)" to false,
            "(not (<= x 0)) (= (* x x) 0)" to true,
            "(not (> x 0)) (= (* x x) 0)" to false,
            "(> x 0) (> y 0) (= (- (* x x) (* y y)) 0)" to false,
            "(> x 0) (< x 0)" to true,
            "(= (- x) 0) (distinct (* x x) 0)" to true,
            "(< (* x x) 0)" to true,
            "(<= (* x x) 0)" to false,
        )) {
            val source = SmtLibPolynomial.parse(
                "(declare-const x Real) (declare-const y Real) (assert (and $assertions))",
            )
            val arithmetic = PolynomialArithmetic()
            val formula = PolynomialFormula.normalize(source.formula, arithmetic)

            val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, Int.MAX_VALUE))
            val refuted = preparePolynomialSignRefutation(atoms, source.realCount, arithmetic).complete()

            assertEquals(expected, refuted, assertions)
        }
    }

    @Test
    fun `guarded signs cannot refute a feasible alternative`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (or (and (> x 0) (= (* x x) 0)) (= x 0)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val atoms = formula.conjunctiveAtoms(arithmetic, Int.MAX_VALUE)

        assertFalse(atoms != null && preparePolynomialSignRefutation(atoms, source.realCount, arithmetic).complete())
    }
}
