package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialFormulaTest {
    @Test
    fun `complemented atoms should reverse truth for every sign and relation`() {
        for (relation in PolynomialRelation.entries) {
            val atom = PolynomialAtom(Polynomial.variable(0), relation)

            val complemented = atom.complemented()

            for (sign in -1..1) assertEquals(!atom.holds(sign), complemented.holds(sign))
            assertEquals(atom.polynomial, complemented.polynomial)
        }
    }

    @Test
    fun `rational scalar equivalent comparisons preserve shared Boolean truth`() {
        val relations = listOf("=" to "=", "distinct" to "distinct", "<" to ">", "<=" to ">=",
            ">" to "<", ">=" to "<=")
        for ((left, reversed) in relations) {
            for ((right, scalar) in listOf(left to "3", reversed to "(- 3)")) {
                val source = SmtLibPolynomial.parse(
                    "(declare-const x Real) (declare-const y Real) (declare-const b Bool) (declare-const c Bool) " +
                        "(assert (and (= b ($left (- x y) 0)) (= c ($right (* $scalar (- x y)) 0)) " +
                        "(not (= b c))))",
                )
                val arithmetic = PolynomialArithmetic()
                val formula = PolynomialFormula.normalize(source.formula, arithmetic)

                val refuted = formula.refuteBooleans(arithmetic, 128, 2048, 4096)

                assertTrue(refuted)
            }
        }
    }

    @Test
    fun `complementary scalar comparisons cannot have equal Boolean truth`() {
        for ((left, right) in listOf("=" to "distinct", "<" to ">=", "<=" to ">")) {
            val source = SmtLibPolynomial.parse(
                "(declare-const x Real) (declare-const y Real) (declare-const b Bool) (declare-const c Bool) " +
                    "(assert (and (= b ($left (- x y) 0)) (= c ($right (* 3 (- x y)) 0)) (= b c)))",
            )
            val arithmetic = PolynomialArithmetic()
            val formula = PolynomialFormula.normalize(source.formula, arithmetic)

            val refuted = formula.refuteBooleans(arithmetic, 128, 2048, 4096)

            assertTrue(refuted)
        }
    }

    @Test
    fun `weak and strict comparisons retain different truth at zero`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (declare-const c Bool) " +
                "(assert (and (= x 0) (= b (<= x 0)) (= c (< x 0)) b (not c)))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount)

        val point = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertEquals(BigFraction.ZERO, point.realValue(0).rational)
        assertEquals(true, point.boolValue(0))
        assertEquals(false, point.boolValue(1))
    }

    @Test
    fun `a variable factor retains its singular Boolean truth`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const b Bool) (declare-const c Bool) " +
                "(assert (and (= x 0) (= y 1) (= b (= (* x y) 0)) (= c (= y 0)) b (not c)))",
        )

        val result = solveQfNra(source.formula, source.boolCount, source.realCount)

        val point = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertEquals(BigFraction.ZERO, point.realValue(0).rational)
        assertEquals(BigFraction.ONE, point.realValue(1).rational)
        assertEquals(true, point.boolValue(0))
        assertEquals(false, point.boolValue(1))
    }

    @Test
    fun `total graph substitution preserves equivalent predicate truth across alternatives`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const z Real) (declare-const b Bool) (declare-const c Bool) " +
                "(assert (and (= z (+ (* 2 x) 1)) (= b (< z 1)) (= c (< x 0)) (not (= b c))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val reduction = PolynomialFormulaReduction.prepare(formula, source.realCount, arithmetic)
            .asSequence().filterNotNull().single()

        val regions = reduction.formula.booleanRegions(arithmetic).asSequence().filterNotNull().toList()

        assertTrue(regions.isEmpty())
    }

    @Test
    fun `shared scalar predicates retract conditioned Boolean pins`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (declare-const c Bool) " +
                "(assert (and (= b (> x 0)) (= c (< (* (- 3) x) 0))))",
        )
        val invocation = PolynomialTheoryService(source.formula, source.boolCount, source.realCount).invocation()
        val fixed = mapOf(0 to BigFraction.ONE)

        try {
            for (other in listOf(true, false, true)) {
                val result = invocation.check(PolynomialCondition(bools = mapOf(0 to true, 1 to other),
                    lower = fixed, upper = fixed))

                if (other) {
                    val point = assertIs<QfNraResult.Satisfiable>(result).assignment
                    assertEquals(BigFraction.ONE, point.realValue(0).rational)
                    assertTrue(point.boolValue(0))
                    assertTrue(point.boolValue(1))
                } else assertIs<QfNraResult.Unsatisfiable>(result)
            }
        } finally {
            invocation.close()
        }
    }

    @Test
    fun `witness guidance retains only unconditional signed atoms`() {
        val source = SmtLibPolynomial.parse(
            """
            (declare-const x Real) (declare-const y Real)
            (assert (and (= y (* x x)) (not (<= x 0))
              (or (= y 5) (= x 6)) (not (and (< x 0) (< y 0)))))
            """.trimIndent(),
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val atoms = assertNotNull(formula.witnessAtoms(arithmetic, 128))

        assertEquals(2, atoms.size)
        assertEquals(setOf(PolynomialRelation.EQ, PolynomialRelation.GT), atoms.map { it.relation }.toSet())
        assertNull(formula.conjunctiveAtoms(arithmetic, 128))
    }

    @Test
    fun `witness guidance admission withholds partial atoms`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (assert (and (> x 0) (> y 0)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val atoms = formula.witnessAtoms(arithmetic, 1)

        assertNull(atoms)
    }

    @Test
    fun `private selections should preserve shared Boolean branch correlation`() {
        val source = SmtLibPolynomial.parse(
            """
            (declare-const x Real) (declare-const b Bool)
            (assert (= (ite b (* x x) 3) 4))
            (assert (= (ite b 5 (* x x)) 4))
            """.trimIndent(),
        )
        val fixed = mapOf(0 to BigFraction.ofLong(2), 1 to BigFraction.ofLong(4), 2 to BigFraction.ofLong(4))

        val result = solveQfNra(
            source.formula,
            source.boolCount,
            source.realCount,
            condition = PolynomialCondition(lower = fixed, upper = fixed),
        )

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `selection invocations should retract Boolean pins between exact completions`() {
        val source = SmtLibPolynomial.parse(
            """
            (declare-const x Real) (declare-const r Real) (declare-const b Bool)
            (assert (= r (ite b (* x x) 3)))
            """.trimIndent(),
        )
        val invocation = PolynomialTheoryService(
            source.formula,
            source.boolCount,
            source.realCount,
            mapOf(0 to BigFraction.ofLong(2)),
        ).invocation()

        try {
            for ((branch, expected) in listOf(true to 4L, false to 3L, true to 4L)) {
                val result = invocation.check(PolynomialCondition(bools = mapOf(0 to branch)))

                val assignment = assertIs<QfNraResult.Satisfiable>(result).assignment
                assertEquals(BigFraction.ofLong(expected), assignment.realValue(1).rational)
                assertEquals(branch, assignment.boolValue(0))
            }
        } finally {
            invocation.close()
        }
    }

    @Test
    fun `Boolean completion propagates implied variables and satisfies formula truth`() {
        val boolDecls = (0..16).joinToString(" ") { "(declare-const b$it Bool)" }
        val chain = (0 until 15).joinToString(" ") { "(or (not b$it) b${it + 1})" }
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) $boolDecls " +
                "(assert (and (or (not (> x 0)) b0) $chain (or (> x 0) b16)))",
        )
        val arithmetic = PolynomialArithmetic()
        val algebraic = AlgebraicArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val witness = checkSample(
            formula, mapOf(0 to algebraic.rational(BigFraction.ONE)), source.boolCount, arithmetic, algebraic,
        )

        val assigned = assertNotNull(witness)
        for (id in 0..15) assertTrue(assigned.boolValue(id))
        assertFalse(assigned.boolValue(16))
    }

    @Test
    fun `Boolean completion refutes unsatisfiable residual with decided branches within bounded work`() {
        val boolDecls = (0..25).joinToString(" ") { "(declare-const b$it Bool)" }
        val decided = (0..23).joinToString(" ") { "(or (> x 0) b$it)" }
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) $boolDecls " +
                "(assert (and $decided (or b24 b25) (or (not b24) b25) (or b24 (not b25)) (or (not b24) (not b25))))",
        )
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = object : ExecutionControl() {
            override fun isCancelled(): Boolean = spent >= 100_000L
            override val accounting: WorkMeter get() = meter
        }
        val algebraic = AlgebraicArithmetic()

        val witness = checkSample(
            formula,
            mapOf(0 to algebraic.rational(BigFraction.ONE)),
            source.boolCount,
            PolynomialArithmetic(cancellation),
            algebraic,
        )

        assertNull(witness)
    }

    @Test
    fun `Boolean completion backtracks over residual Boolean choices without rescanning decided atoms`() {
        val realDecls = (0 until 40).joinToString(" ") { "(declare-const x$it Real)" }
        val atomChecks = (0 until 40).joinToString(" ") { "(> x$it 0)" }
        val source = SmtLibPolynomial.parse(
            "$realDecls (declare-const a Bool) (declare-const b Bool) (declare-const c Bool) " +
                "(assert (and $atomChecks (or a b) (or a (not b)) (or (not a) c) (or (not a) (not b))))",
        )
        val arithmetic = PolynomialArithmetic()
        val algebraic = AlgebraicArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val coordinates = (0 until 40).associateWith { algebraic.rational(BigFraction.ONE) }

        val witness = checkSample(formula, coordinates, source.boolCount, arithmetic, algebraic)

        val assigned = assertNotNull(witness)
        assertTrue(assigned.boolValue(0))
        assertFalse(assigned.boolValue(1))
        assertTrue(assigned.boolValue(2))
    }

    @Test
    fun `Boolean completion handles formulas with no active Boolean variables`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (> x 0))")
        val arithmetic = PolynomialArithmetic()
        val algebraic = AlgebraicArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val sat = checkSample(formula, mapOf(0 to algebraic.rational(BigFraction.ONE)), 2, arithmetic, algebraic)
        val unsat = checkSample(formula, mapOf(0 to algebraic.rational(BigFraction.ZERO)), 2, arithmetic, algebraic)

        val assigned = assertNotNull(sat)
        assertFalse(assigned.boolValue(0))
        assertFalse(assigned.boolValue(1))
        assertNull(unsat)
    }
}
