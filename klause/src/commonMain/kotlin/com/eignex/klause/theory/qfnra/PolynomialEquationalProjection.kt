package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.magnitudeBitLength

internal class PolynomialEquationalProjection(
    val variable: Int,
    val replacement: Polynomial,
    val equation: Polynomial,
)

internal fun equationalSection(
    equations: List<Polynomial>,
    family: List<Polynomial>,
    arithmetic: PolynomialArithmetic,
): PolynomialEquationalProjection? {
    if (equations.isEmpty()) return null
    val occurrences = MutableIntIntMap()
    for (polynomial in family) {
        for (variable in polynomial.variables) {
            arithmetic.step()
            occurrences.addTo(variable, 1)
        }
    }
    return equationalSection(equations, { occurrences.getOrDefault(it, 1) }, arithmetic)
}

internal fun equationalSection(
    equations: List<Polynomial>,
    occurrences: (Int) -> Int,
    arithmetic: PolynomialArithmetic,
): PolynomialEquationalProjection? {
    if (equations.isEmpty()) return null
    var best: SectionPivot? = null
    for (polynomial in equations) {
        arithmetic.step()
        val terms = polynomial.terms
        val counts = MutableIntIntMap()
        for (term in terms) {
            for (variable in term.monomial.variables) {
                arithmetic.step()
                counts.addTo(variable, 1)
            }
        }
        for (term in terms) {
            arithmetic.step()
            val variable = term.monomial.variables.singleOrNull() ?: continue
            if (term.monomial.exponent(variable) != 1 || counts.getOrDefault(variable, 0) != 1) continue
            val fill = (terms.size - 1).toLong() * (maxOf(1, occurrences(variable)) - 1)
            val bits = term.coefficient.num.magnitudeBitLength().toLong() + term.coefficient.den.magnitudeBitLength()
            val candidate = SectionPivot(polynomial, variable, term, fill, bits)
            if (best == null || candidate.before(best)) best = candidate
        }
    }
    val pivot = best ?: return null
    val remainder = ArrayList<PolynomialTerm>()
    for (term in pivot.polynomial.terms) {
        arithmetic.step()
        if (term != pivot.term) remainder.add(term)
    }
    // A nonzero rational coefficient makes the section total, including singular base points.
    val replacement = arithmetic.scale(Polynomial.of(remainder), pivot.term.coefficient.reciprocal().negated())
    return PolynomialEquationalProjection(pivot.variable, replacement, pivot.polynomial)
}

internal fun hasLinearPivot(polynomial: Polynomial, arithmetic: PolynomialArithmetic): Boolean {
    val terms = polynomial.terms
    if (terms.isEmpty()) return false
    val counts = MutableIntIntMap()
    for (term in terms) {
        for (variable in term.monomial.variables) {
            arithmetic.step()
            counts.addTo(variable, 1)
        }
    }
    for (term in terms) {
        arithmetic.step()
        val variable = term.monomial.variables.singleOrNull() ?: continue
        if (term.monomial.exponent(variable) == 1 && counts.getOrDefault(variable, 0) == 1) return true
    }
    return false
}

private class SectionPivot(
    val polynomial: Polynomial,
    val variable: Int,
    val term: PolynomialTerm,
    val fill: Long,
    val bits: Long,
) {
    fun before(other: SectionPivot): Boolean = when {
        fill != other.fill -> fill < other.fill
        bits != other.bits -> bits < other.bits
        else -> variable > other.variable
    }
}
