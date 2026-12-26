package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialAffineReductionTest {
    @Test
    fun `affine bound consequences remain visible without coordinate elimination`() {
        val arithmetic = PolynomialArithmetic()
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val cube = arithmetic.power(x, 3)
        val atoms = listOf(PolynomialAtom(y, PolynomialRelation.GE),
            PolynomialAtom(arithmetic.subtract(cube, y), PolynomialRelation.GT),
            PolynomialAtom(arithmetic.subtract(arithmetic.power(y, 2), Polynomial.ONE), PolynomialRelation.GE))
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())

        val reduction = PolynomialAffineReduction.prepare(formula, region, 2, arithmetic)
            .asSequence().filterNotNull().single()

        assertFalse(reduction.inconsistent)
        assertTrue(reduction.changed)
        assertEquals(0, reduction.eliminatedCount)
        assertEquals(PolynomialAtom(cube, PolynomialRelation.GT), reduction.atoms.first())
        assertTrue(atoms.all { it in reduction.atoms })
    }

    @Test
    fun `predicate remainders retain changes without eliminating coordinates`() {
        val arithmetic = PolynomialArithmetic()
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val norm = arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2))
        val expression = arithmetic.add(norm, x)
        val equation = PolynomialAtom(arithmetic.subtract(norm, Polynomial.ONE), PolynomialRelation.EQ)
        val formula = PolynomialFormula.conjunction(listOf(
            equation,
            PolynomialAtom(arithmetic.subtract(arithmetic.scale(expression, BigFraction.ofLong(4)),
                Polynomial.constant(BigFraction.ofLong(5))), PolynomialRelation.GT),
            PolynomialAtom(arithmetic.subtract(arithmetic.scale(expression, BigFraction.ofLong(3)),
                Polynomial.constant(BigFraction.ofLong(4))), PolynomialRelation.LT),
        ), arithmetic)
        val region = PolynomialBooleanRegion(mapOf(0 to true, 1 to true, 2 to true), emptyMap())

        val result = PolynomialAffineReduction.prepare(formula, region, 2, arithmetic)
            .asSequence().filterNotNull().single()

        assertFalse(result.inconsistent)
        assertTrue(result.changed)
        assertEquals(0, result.eliminatedCount)
        assertEquals(listOf(equation,
            PolynomialAtom(arithmetic.subtract(arithmetic.scale(x, BigFraction.ofLong(4)), Polynomial.ONE),
                PolynomialRelation.GT),
            PolynomialAtom(arithmetic.subtract(arithmetic.scale(x, BigFraction.ofLong(3)), Polynomial.ONE),
                PolynomialRelation.LT)), result.atoms)
    }

    @Test
    fun `coincident weak graph bounds eliminate a coordinate with nonlinear occurrences`() {
        val arithmetic = PolynomialArithmetic()
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val graph = arithmetic.subtract(y, arithmetic.scale(x, BigFraction.ofLong(8)))
        val formula = PolynomialFormula.conjunction(listOf(
            PolynomialAtom(graph, PolynomialRelation.LE),
            PolynomialAtom(arithmetic.scale(graph, BigFraction.ofLong(-2)), PolynomialRelation.LE),
            PolynomialAtom(arithmetic.multiply(x, y), PolynomialRelation.GT),
        ), arithmetic)
        val region = PolynomialBooleanRegion(mapOf(0 to true, 1 to true, 2 to true), emptyMap())

        val result = PolynomialAffineReduction.prepare(formula, region, 2, arithmetic)
            .asSequence().filterNotNull().single()

        assertFalse(result.inconsistent)
        assertEquals(1, result.eliminatedCount)
        val atom = result.atoms.single()
        assertEquals(PolynomialRelation.GT, atom.relation)
        assertEquals(arithmetic.scale(arithmetic.multiply(x, x), BigFraction.ofLong(8)), atom.polynomial)
    }

    @Test
    fun `graph substitution exposes further coincident weak bounds`() {
        val arithmetic = PolynomialArithmetic()
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val z = Polynomial.variable(2)
        val formula = PolynomialFormula.conjunction(listOf(
            PolynomialAtom(arithmetic.subtract(z, y), PolynomialRelation.EQ),
            PolynomialAtom(arithmetic.subtract(x, z), PolynomialRelation.LE),
            PolynomialAtom(arithmetic.subtract(y, x), PolynomialRelation.LE),
            PolynomialAtom(arithmetic.multiply(x, y), PolynomialRelation.GT),
        ), arithmetic)
        val region = PolynomialBooleanRegion(mapOf(0 to true, 1 to true, 2 to true, 3 to true), emptyMap())

        val result = PolynomialAffineReduction.prepare(formula, region, 3, arithmetic)
            .asSequence().filterNotNull().single()

        assertFalse(result.inconsistent)
        assertEquals(2, result.eliminatedCount)
        assertEquals(PolynomialAtom(arithmetic.multiply(x, x), PolynomialRelation.GT), result.atoms.single())
    }

    @Test
    fun `containing cancellation withholds a partially eliminated region`() {
        var stopped = false
        val arithmetic = PolynomialArithmetic(ExecutionControl { stopped })
        val polynomial = arithmetic.subtract(Polynomial.variable(0), Polynomial.variable(1))
        val formula = PolynomialFormula.conjunction(listOf(
            PolynomialAtom(polynomial, PolynomialRelation.GE),
            PolynomialAtom(polynomial, PolynomialRelation.LE),
        ), arithmetic)
        val region = PolynomialBooleanRegion(mapOf(0 to true, 1 to true), emptyMap())
        val pending = PolynomialAffineReduction.prepare(formula, region, 2, arithmetic)
        assertNull(pending.next())

        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
    }

    @Test
    fun `affine elimination skips unaffected atoms across unrelated inequalities`() {
        val build = PolynomialArithmetic()
        val equationCount = 60
        val unrelatedCount = 240
        val z0 = Polynomial.variable(2 * equationCount)
        val z1 = Polynomial.variable(2 * equationCount + 1)
        val z0Cube = build.power(z0, 3)
        val z1Cube = build.power(z1, 3)
        val realCount = 2 * equationCount + 2
        val atoms = ArrayList<PolynomialAtom>(equationCount + unrelatedCount)
        for (i in 0 until equationCount) {
            val left = Polynomial.variable(2 * i)
            val right = Polynomial.variable(2 * i + 1)
            atoms.add(PolynomialAtom(build.subtract(left, build.add(right, Polynomial.ONE)), PolynomialRelation.EQ))
        }
        for (j in 1..unrelatedCount) {
            val weight = BigFraction.ofLong(j.toLong())
            val poly = build.subtract(build.add(z0Cube, build.scale(z1Cube, weight)), Polynomial.constant(weight))
            atoms.add(PolynomialAtom(poly, PolynomialRelation.GT))
        }
        val formula = PolynomialFormula.conjunction(atoms, build)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 100_000L }, meter)

        val reduction = PolynomialAffineReduction.prepare(
            formula, region, realCount, PolynomialArithmetic(cancellation),
        ).asSequence().filterNotNull().single()

        assertFalse(reduction.inconsistent)
        assertEquals(equationCount, reduction.eliminatedCount)
        assertEquals(unrelatedCount, reduction.atoms.size)
    }

    @Test
    fun `affine elimination refutes complementary pairwise bounds`() {
        val arithmetic = PolynomialArithmetic()
        val x0 = Polynomial.variable(0)
        val productA = arithmetic.multiply(Polynomial.variable(1), Polynomial.variable(2))
        val productB = arithmetic.multiply(Polynomial.variable(3), Polynomial.variable(4))
        val formula = PolynomialFormula.conjunction(listOf(
            PolynomialAtom(arithmetic.subtract(x0, productA), PolynomialRelation.GE),
            PolynomialAtom(arithmetic.subtract(x0, productB), PolynomialRelation.LT),
            PolynomialAtom(arithmetic.subtract(productA, productB), PolynomialRelation.GE),
        ), arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())

        val reduction = PolynomialAffineReduction.prepare(formula, region, 5, arithmetic)
            .asSequence().filterNotNull().single()

        assertTrue(reduction.inconsistent)
    }

    @Test
    fun `affine fibre reconstruction prefers integer coordinates when available`() {
        val arithmetic = PolynomialArithmetic()
        val algebraic = AlgebraicArithmetic(arithmetic)
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val formula = PolynomialFormula.conjunction(listOf(
            PolynomialAtom(x, PolynomialRelation.GE),
            PolynomialAtom(
                arithmetic.subtract(x, Polynomial.constant(BigFraction.ofLong(65535))),
                PolynomialRelation.LE,
            ),
            PolynomialAtom(
                arithmetic.add(arithmetic.scale(y, BigFraction.ofLong(2)), Polynomial.constant(BigFraction.ofLong(3))),
                PolynomialRelation.GT,
            ),
            PolynomialAtom(arithmetic.add(y, Polynomial.ONE), PolynomialRelation.LE),
        ), arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())

        val reduction = PolynomialAffineReduction.prepare(formula, region, 2, arithmetic)
            .asSequence().filterNotNull().single()
        assertFalse(reduction.inconsistent)
        assertEquals(2, reduction.eliminatedCount)
        val seed = QfNraAssignment(BooleanArray(0), List(2) { algebraic.rational(BigFraction.ZERO) })
        val point = reduction.prepareReconstruction(seed, arithmetic, algebraic)
            .asSequence().filterNotNull().single()

        assertNotNull(algebraic.exactInteger(point.getValue(0)))
        assertEquals(BigFraction.MINUS_ONE, point.getValue(1).rational)
    }
}
