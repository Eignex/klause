package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.util.ExecutionControl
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
    fun `appended predicates retain earlier sign restrictions`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) " +
                "(assert (> x 0)) (assert (> y 0)) (assert (< (* x y) 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        propagation.prepare(atoms.take(2)).asSequence().filterNotNull().single()

        val conflict = propagation.prepare(atoms.drop(2)).asSequence().filterNotNull().single()

        assertTrue(conflict)
    }

    @Test
    fun `new restrictions revisit existing adjacent predicates`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) " +
                "(assert (< (* x y) 0)) (assert (> x 0)) (assert (>= y 0))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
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
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        for (atom in atoms.dropLast(1)) {
            propagation.prepare(listOf(atom)).asSequence().filterNotNull().single()
        }

        val conflict = propagation.prepare(atoms.takeLast(1)).asSequence().filterNotNull().single()

        assertFalse(conflict)
    }

    @Test
    fun `nonpositive even power outputs retain their zero fiber`() {
        val declarations = (0..32).joinToString(" ") { "(declare-const x$it Real)" }
        val source = SmtLibPolynomial.parse(
            "$declarations (assert (= x1 (* x0 x0))) (assert (<= x1 0)) (assert (= x0 0))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount)

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        val algebraic = AlgebraicArithmetic()
        assertEquals(0, algebraic.sign(witness.realValue(0)))
        assertEquals(0, algebraic.sign(witness.realValue(1)))
    }

    @Test
    fun `opposite signed terms can cancel in a required zero`() {
        val declarations = (0..32).joinToString(" ") { "(declare-const x$it Real)" }
        val source = SmtLibPolynomial.parse(
            "$declarations (assert (> x0 0)) (assert (< x1 0)) " +
                "(assert (= x2 (+ x0 x1))) (assert (= x2 0))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount)

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        val algebraic = AlgebraicArithmetic()
        assertTrue(algebraic.sign(witness.realValue(0)) > 0)
        assertTrue(algebraic.sign(witness.realValue(1)) < 0)
        assertEquals(0, algebraic.sign(algebraic.add(witness.realValue(0), witness.realValue(1))))
    }

    @Test
    fun `negative coefficients retain even power contradiction direction`() {
        val declarations = (0..32).joinToString(" ") { "(declare-const x$it Real)" }
        val source = SmtLibPolynomial.parse(
            "$declarations (assert (< x0 0)) (assert (= x1 (- (* x0 x0)))) (assert (>= x1 0))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount,
            QfNraParams(maximumWork = 50_000))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `a sign refuted region leaves a feasible Boolean alternative`() {
        val declarations = (0..32).joinToString(" ") { "(declare-const x$it Real)" }
        val source = SmtLibPolynomial.parse(
            "$declarations (assert (or (and (> x0 0) (= x1 (* x0 x0)) (< x1 0)) " +
                "(and (= x0 0) (= x1 0))))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount)

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        val algebraic = AlgebraicArithmetic()
        assertEquals(0, algebraic.sign(witness.realValue(0)))
        assertEquals(0, algebraic.sign(witness.realValue(1)))
    }

    @Test
    fun `interruption during sign propagation withholds the refutation`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (> x 0)) (assert (= (* x x) 0))")
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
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
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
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
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val atoms = assertNotNull(formula.conjunctiveAtoms(arithmetic, 128))
        val propagation = PolynomialSignPropagation(source.realCount, arithmetic)
        assertFalse(propagation.prepare(atoms.subList(0, 2)).asSequence().filterNotNull().single())
        val mark = propagation.checkpoint()

        assertTrue(propagation.prepare(listOf(atoms[2])).asSequence().filterNotNull().single())
        propagation.restore(mark)

        assertTrue(propagation.prepare(atoms.subList(3, 5)).asSequence().filterNotNull().single())
        propagation.restore(mark)
        assertFalse(propagation.prepare(listOf(atoms[5])).asSequence().filterNotNull().single())
    }
}
