package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PolynomialCellSearchTest {
    private val polynomial = PolynomialArithmetic()
    private val x = Polynomial.variable(0)
    private val y = Polynomial.variable(1)

    @Test
    fun `backtracking should recheck predicates of the changed coordinate`() {
        val atoms = listOf(
            PolynomialAtom(polynomial.subtract(polynomial.power(x, 2), constant(2)), PolynomialRelation.EQ),
            PolynomialAtom(polynomial.subtract(polynomial.power(y, 2), x), PolynomialRelation.EQ),
            PolynomialAtom(y, PolynomialRelation.GT),
        )

        val point = assertNotNull(search(atoms))

        val algebraic = AlgebraicArithmetic()
        for (atom in atoms) assertEquals(true, atom.holds(algebraic.signAt(atom.polynomial, point)))
    }

    @Test
    fun `constant sign evidence should refute a region before lifting`() {
        val atoms = listOf(
            PolynomialAtom(polynomial.subtract(polynomial.power(x, 2), constant(2)), PolynomialRelation.EQ),
            PolynomialAtom(polynomial.add(polynomial.power(y, 2), constant(1)), PolynomialRelation.LT),
        )

        assertNull(search(atoms))
    }

    @Test
    fun `settled predicates should not consume work in every descendant cell`() {
        val settled = (1L..40L).map {
            PolynomialAtom(polynomial.add(polynomial.multiply(x, constant(it)), constant(100)), PolynomialRelation.GT)
        }
        val pending = (1L..20L).map {
            PolynomialAtom(polynomial.subtract(y, constant(it)), PolynomialRelation.NE)
        }
        val contradiction = listOf(
            PolynomialAtom(polynomial.subtract(y, constant(10)), PolynomialRelation.GT),
            PolynomialAtom(polynomial.subtract(polynomial.power(y, 2), constant(50)), PolynomialRelation.LT),
        )
        val atoms = settled + pending + contradiction

        assertNull(search(atoms, maximumWork = 40_000))
    }

    private fun search(atoms: List<PolynomialAtom>, maximumWork: Long? = null): Map<Int, AlgebraicReal>? {
        val formula = PolynomialFormula.conjunction(atoms, polynomial)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val projection = PolynomialProjection.compute(formula.atoms.map { it.polynomial }, 2, polynomial)
        val work = QfNraWork(QfNraParams(maximumWork = maximumWork))
        val arithmetic = PolynomialArithmetic(work)
        val cells = prepareCellSearch(formula, region, projection, arithmetic, AlgebraicArithmetic(arithmetic), work,
            emptyMap())
        while (true) cells.next()?.let { return it.point }
    }

    private fun constant(value: Long): Polynomial = Polynomial.constant(BigFraction.ofLong(value))
}
