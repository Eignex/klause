package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceDefinition.Atan2
import com.eignex.klause.ir.QuadraticSourceDefinition.Circular
import com.eignex.klause.ir.QuadraticSourceDefinition.Exponential
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.lp.relaxation.NumericalEnvelopeRow
import com.eignex.klause.lp.relaxation.forEachMcCormickPlane
import kotlin.math.nextDown
import kotlin.math.nextUp

internal val NUMERICAL_DOMAIN_CONFLICT = NumericalEnvelopeRow(intArrayOf(), doubleArrayOf(), Relation.GE, 1.0)

internal enum class StrictZeroSide { NEGATIVE, POSITIVE, CONFLICT }

internal class NumericalPolynomialEnvelope private constructor(
    private val sourceColumns: Int,
    private val baseRows: List<NumericalEnvelopeRow>,
    val products: List<PolynomialEnvelopeProduct>,
    val exponentials: List<Exponential>,
    val circulars: List<Circular>,
    val angles: List<Atan2>,
    private val strictAngleSides: Map<Int, StrictZeroSide>,
) {
    val columns: Int get() = sourceColumns + products.size

    fun node(
        scope: List<NumericalEnvelopeInterval>,
        arithmetic: PolynomialArithmetic,
    ): NumericalPolynomialNode? {
        val bounds = scope.toMutableList()
        val rows = baseRows.toMutableList()
        val extraRows = 4L * products.size + 5L * exponentials.size + 2L * circulars.size + angles.size
        arithmetic.matrixCells(rows.size.toLong() + extraRows + 1L, columns.toLong() + rows.size + extraRows + 2L)
        for (exponential in exponentials) {
            arithmetic.step()
            exponential.appendEnvelope(bounds, rows, arithmetic::step)
        }
        for (circular in circulars) {
            arithmetic.step()
            circular.appendEnvelope(bounds, rows, arithmetic::step)
        }
        for (angle in angles) {
            arithmetic.step()
            angle.appendEnvelope(bounds, rows, strictAngleSides, arithmetic::step)
        }
        for (product in products) {
            arithmetic.step()
            val left = bounds[product.left]
            val right = bounds[product.right]
            val image = if (product.left == product.right) squareImage(left) else productImage(left, right)
            if (product.result == bounds.size) bounds.add(image)
            else bounds[product.result] = bounds[product.result].intersect(image)
            if (product.left == product.right) appendSquare(rows, product, left)
            else appendProduct(rows, product, left, right)
        }
        if (bounds.any { it.lower > it.upper } || rows.any { row ->
                arithmetic.step()
                !row.rhs.isFinite() || row.coefficients.any { !it.isFinite() }
            }) return null
        return NumericalPolynomialNode(bounds, rows)
    }

    companion object {
        fun prepare(
            atoms: List<PolynomialAtom>,
            variables: Int,
            arithmetic: PolynomialArithmetic,
            exponentials: List<Exponential> = emptyList(),
            circulars: List<Circular> = emptyList(),
            angles: List<Atan2> = emptyList(),
        ): NumericalPolynomialEnvelope? {
            arithmetic.matrixCells(1, variables.toLong())
            val products = ArrayList<PolynomialEnvelopeProduct>()
            val rows = ArrayList<NumericalEnvelopeRow>()
            val lifts = PolynomialEnvelopeColumns(variables, arithmetic) { left, right, monomial ->
                val result = variables + products.size
                products.add(PolynomialEnvelopeProduct(left, right, result, monomial.variables))
                result
            }
            for (atom in atoms) {
                arithmetic.step()
                val columns = IntArray(atom.polynomial.terms.size)
                val coefficients = DoubleArray(columns.size)
                var rhs = 0.0
                var used = 0
                for ((monomial, coefficient) in atom.polynomial.terms) {
                    arithmetic.step()
                    val value = coefficient.toDouble()
                    if (!value.isFinite() || (value == 0.0 && !coefficient.isZero)) return null
                    if (monomial == Monomial.ONE) {
                        rhs = -value
                    } else {
                        columns[used] = lifts.column(monomial)
                        coefficients[used++] = value
                    }
                }
                val relation = when (atom.relation) {
                    PolynomialRelation.LE, PolynomialRelation.LT -> Relation.LE
                    PolynomialRelation.GE, PolynomialRelation.GT -> Relation.GE
                    PolynomialRelation.EQ -> Relation.EQ
                    PolynomialRelation.NE -> error("disequalities require separate spatial regions")
                }
                val strict = atom.relation == PolynomialRelation.LT || atom.relation == PolynomialRelation.GT
                rows.add(NumericalEnvelopeRow(columns.copyOf(used), coefficients.copyOf(used), relation, rhs, strict))
            }
            if (exponentials.isNotEmpty()) {
                val images = exponentials.mapTo(HashSet()) { it.result }
                if (rows.any { it.excludesPositiveImage(images, arithmetic) }) rows += NUMERICAL_DOMAIN_CONFLICT
            }
            val sides = strictAngleSides(rows, angles, arithmetic)
            return NumericalPolynomialEnvelope(variables, rows, products, exponentials, circulars, angles, sides)
        }
    }
}

private fun strictAngleSides(
    rows: List<NumericalEnvelopeRow>,
    angles: List<Atan2>,
    arithmetic: PolynomialArithmetic,
): Map<Int, StrictZeroSide> {
    if (angles.isEmpty()) return emptyMap()
    val coordinates = HashSet<Int>()
    for (angle in angles) {
        arithmetic.step()
        coordinates += angle.ordinate
        coordinates += angle.abscissa
    }
    val sides = HashMap<Int, StrictZeroSide>()
    for (row in rows) {
        arithmetic.step()
        if (!row.strict || row.rhs != 0.0 || row.columns.size != 1) continue
        val coordinate = row.columns[0]
        if (coordinate !in coordinates) continue
        val positive = when (row.relation) {
            Relation.GE -> row.coefficients[0] > 0.0
            Relation.LE -> row.coefficients[0] < 0.0
            Relation.EQ -> continue
        }
        val side = if (positive) StrictZeroSide.POSITIVE else StrictZeroSide.NEGATIVE
        val previous = sides[coordinate]
        sides[coordinate] = if (previous == null || previous == side) side else StrictZeroSide.CONFLICT
    }
    return sides
}

private fun NumericalEnvelopeRow.excludesPositiveImage(images: Set<Int>, arithmetic: PolynomialArithmetic): Boolean {
    arithmetic.step()
    if (rhs != 0.0 || columns.size != 1 || columns[0] !in images) return false
    return when (relation) {
        Relation.EQ -> true
        Relation.LE -> coefficients[0] > 0.0
        Relation.GE -> coefficients[0] < 0.0
    }
}

internal class NumericalPolynomialNode(
    val bounds: List<NumericalEnvelopeInterval>,
    val rows: List<NumericalEnvelopeRow>,
)

private fun squareImage(interval: NumericalEnvelopeInterval): NumericalEnvelopeInterval {
    val lo = interval.lower
    val hi = interval.upper
    val nearest = when {
        lo > 0.0 -> lo
        hi < 0.0 -> hi
        else -> 0.0
    }
    val lower = (nearest * nearest).nextDown().coerceAtLeast(0.0)
    val upper = maxOf(lo * lo, hi * hi).nextUp()
    return NumericalEnvelopeInterval(lower, upper)
}

private fun productImage(
    left: NumericalEnvelopeInterval,
    right: NumericalEnvelopeInterval,
): NumericalEnvelopeInterval {
    if ((left.fixed && left.lower == 0.0) || (right.fixed && right.lower == 0.0)) {
        return NumericalEnvelopeInterval(0.0, 0.0)
    }
    fun corner(a: Double, b: Double): Double = if (a == 0.0 || b == 0.0) 0.0 else a * b
    val corners = doubleArrayOf(corner(left.lower, right.lower), corner(left.lower, right.upper),
        corner(left.upper, right.lower), corner(left.upper, right.upper))
    return NumericalEnvelopeInterval(corners.min().nextDown(), corners.max().nextUp())
}

internal fun numericalSquareTangent(product: PolynomialEnvelopeProduct, at: Double): NumericalEnvelopeRow =
    NumericalEnvelopeRow(intArrayOf(product.left, product.result), doubleArrayOf(2.0 * at, -1.0),
        Relation.LE, (at * at).nextUp())

private fun appendSquare(
    rows: MutableList<NumericalEnvelopeRow>,
    product: PolynomialEnvelopeProduct,
    interval: NumericalEnvelopeInterval,
) {
    val lo = interval.lower
    val hi = interval.upper
    rows += numericalSquareTangent(product, 0.0)
    if (lo.isFinite() && lo != 0.0) rows += numericalSquareTangent(product, lo)
    if (hi.isFinite() && hi != 0.0 && hi != lo) rows += numericalSquareTangent(product, hi)
    if (!interval.bounded) return
    val slope = lo + hi

    // x² - slope*x is convex, so the two endpoints bound it even when the secant slope rounds.
    fun outward(at: Double): Double {
        val diff = at - slope
        val rounded = if (at >= 0.0) diff.nextUp() else diff.nextDown()
        return (at * rounded).nextUp()
    }
    rows += NumericalEnvelopeRow(intArrayOf(product.left, product.result), doubleArrayOf(-slope, 1.0),
        Relation.LE, maxOf(outward(lo), outward(hi)))
}

private fun appendProduct(
    rows: MutableList<NumericalEnvelopeRow>,
    product: PolynomialEnvelopeProduct,
    left: NumericalEnvelopeInterval,
    right: NumericalEnvelopeInterval,
) {
    if (left.fixed || right.fixed) {
        val other = if (left.fixed) product.right else product.left
        val value = if (left.fixed) left.lower else right.lower
        rows += NumericalEnvelopeRow(intArrayOf(product.result, other), doubleArrayOf(1.0, -value),
            Relation.EQ, 0.0)
        return
    }
    forEachMcCormickPlane(left.lower, left.upper, right.lower, right.upper) { a, b, upper ->
        if (!a.isFinite() || !b.isFinite()) return@forEachMcCormickPlane
        val sign = if (upper) -1.0 else 1.0
        val bound = (sign * (a * b)).nextUp()
        if (!bound.isFinite()) return@forEachMcCormickPlane
        rows += NumericalEnvelopeRow(intArrayOf(product.left, product.right, product.result),
            doubleArrayOf(sign * b, sign * a, -sign), Relation.LE, bound)
    }
}
