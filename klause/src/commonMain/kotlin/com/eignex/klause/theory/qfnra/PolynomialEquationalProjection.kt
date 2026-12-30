package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.util.collections.MutableIntIntMap

internal class PolynomialEquationalProjection(
    val variable: Int,
    val replacement: Polynomial,
    val equation: Polynomial,
    val slot: Int = -1,
)

internal fun equationalSection(
    equation: Polynomial,
    arithmetic: PolynomialArithmetic,
): PolynomialEquationalProjection? {
    arithmetic.step()
    return linearPivots(equation, arithmetic).map {
        arithmetic.step()
        SectionPivot(equation, it, occurrences = 1)
    }.minOrNull()?.section(arithmetic)
}

// A term `c * variable` whose variable occurs in no other term of its equation.
internal class LinearPivot(val variable: Int, val term: PolynomialTerm) {
    val bits: Long = term.coefficient.numeratorBitLength().toLong() + term.coefficient.denominatorBitLength()
}

// The linear pivots of polynomial in ascending variable order.
internal fun linearPivots(polynomial: Polynomial, arithmetic: PolynomialArithmetic): List<LinearPivot> {
    val terms = polynomial.terms
    val counts = MutableIntIntMap()
    for (term in terms) {
        for (index in 0 until term.monomial.variableCount) {
            arithmetic.step()
            counts.addTo(term.monomial.variableAt(index), 1)
        }
    }
    val pivots = ArrayList<LinearPivot>()
    for (term in terms) {
        arithmetic.step()
        val variable = term.monomial.univariateVariable ?: continue
        if (term.monomial.univariateDegree != 1 || counts.getOrDefault(variable, 0) != 1) continue
        pivots.add(LinearPivot(variable, term))
    }
    return pivots
}

// A pivot scored by the fill its substitution causes, then its coefficient size, preferring later variables.
internal class SectionPivot(
    private val polynomial: Polynomial,
    private val pivot: LinearPivot,
    occurrences: Int,
) : Comparable<SectionPivot> {
    private val fill = (polynomial.termCount - 1).toLong() * (maxOf(1, occurrences) - 1)

    override fun compareTo(other: SectionPivot): Int {
        if (fill != other.fill) return fill.compareTo(other.fill)
        if (pivot.bits != other.pivot.bits) return pivot.bits.compareTo(other.pivot.bits)
        return other.pivot.variable.compareTo(pivot.variable)
    }

    fun section(arithmetic: PolynomialArithmetic, slot: Int = -1): PolynomialEquationalProjection {
        val remainder = ArrayList<PolynomialTerm>()
        for (term in polynomial.terms) {
            arithmetic.step()
            if (term != pivot.term) remainder.add(term)
        }
        // A nonzero rational coefficient makes the section total, including singular base points.
        val replacement = arithmetic.scale(Polynomial.of(remainder), pivot.term.coefficient.reciprocal().negated())
        return PolynomialEquationalProjection(pivot.variable, replacement, polynomial, slot)
    }
}
