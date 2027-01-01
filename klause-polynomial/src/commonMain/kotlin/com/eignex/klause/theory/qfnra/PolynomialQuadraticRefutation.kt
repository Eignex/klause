package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.quadratic.QuadraticCandidates
import com.eignex.klause.arithmetic.quadratic.QuadraticCertification
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticModel
import com.eignex.klause.arithmetic.quadratic.QuadraticRowRelation
import com.eignex.klause.ir.PolynomialRelation

@InternalKlauseApi
fun preparePolynomialQuadraticRefutation(
    atoms: List<PolynomialAtom>,
    arithmetic: PolynomialArithmetic,
): Iterator<Boolean?> = arithmetic.execution.iterator(sequence {
    val control = QuadraticControl(execution = arithmetic.execution)
    val candidates = QuadraticCandidates(control)
    val checker = QuadraticCertification(control)
    for (atom in atoms) {
        for (objective in quadraticOrientations(atom, arithmetic)) {
            val model = quadraticModel(objective.polynomial, arithmetic) ?: continue
            if (!checker.positiveSemidefinite(model)) continue
            if (quadraticConflict(model, objective.relation == PolynomialRelation.LT, candidates, checker)) {
                yield(true)
                return@sequence
            }
            yield(null)
            val coordinates = objective.polynomial.variables
            for (premise in atoms) {
                arithmetic.step()
                val row = affineRow(premise, model.dimension, arithmetic, coordinates) ?: continue
                try {
                    val size = model.dimension.toLong() + 2
                    arithmetic.matrixCells(size, size)
                } catch (_: PolynomialResourceLimit) {
                    continue
                }
                val constrained = QuadraticModel(model.linear, model.hessian, model.constant, listOf(row))
                if (quadraticConflict(constrained, objective.relation == PolynomialRelation.LT, candidates, checker)) {
                    yield(true)
                    return@sequence
                }
                yield(null)
            }
        }
        yield(null)
    }
    yield(false)
}.iterator())

private fun quadraticOrientations(atom: PolynomialAtom, arithmetic: PolynomialArithmetic): List<PolynomialAtom> {
    arithmetic.step()
    return when (atom.relation) {
        PolynomialRelation.LE, PolynomialRelation.LT -> listOf(atom)
        PolynomialRelation.GE -> listOf(PolynomialAtom(arithmetic.negate(atom.polynomial), PolynomialRelation.LE))
        PolynomialRelation.GT -> listOf(PolynomialAtom(arithmetic.negate(atom.polynomial), PolynomialRelation.LT))
        PolynomialRelation.EQ -> listOf(atom, PolynomialAtom(arithmetic.negate(atom.polynomial), atom.relation))
        PolynomialRelation.NE -> emptyList()
    }
}

private fun quadraticModel(polynomial: Polynomial, arithmetic: PolynomialArithmetic): QuadraticModel? {
    val terms = polynomial.terms
    var quadratic = false
    for (term in terms) {
        arithmetic.step()
        val degree = term.monomial.variables.sumOf {
            arithmetic.step()
            term.monomial.exponent(it).toLong()
        }
        if (degree > 2) return null
        if (degree == 2L) quadratic = true
    }
    if (!quadratic) return null
    val coordinates = polynomial.variables
    try {
        val size = coordinates.size.toLong() + 1
        arithmetic.matrixCells(size, size)
    } catch (_: PolynomialResourceLimit) {
        return null
    }
    val ids = coordinates.withIndex().associate {
        arithmetic.step()
        it.value to it.index
    }
    return buildQuadraticModel(polynomial, coordinates.size, emptyList(), arithmetic, arithmetic::step, ids::getValue)
}

private fun quadraticConflict(
    model: QuadraticModel,
    strict: Boolean,
    candidates: QuadraticCandidates,
    checker: QuadraticCertification,
): Boolean {
    val stationary = candidates.stationary(model, model.rows.indices.toList()) ?: return false
    val bound = checker.bound(model, stationary) ?: return false
    if (bound.value.signum() > 0) return true
    if (!bound.value.isZero) return false
    // Positive weight on a strict premise makes equality with the certified lower bound impossible.
    return strict || model.rows.indices.any {
        model.rows[it].relation == QuadraticRowRelation.LT && stationary.multipliers[it].signum() > 0
    }
}
