package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.quadratic.CheckedQuadraticOptimum
import com.eignex.klause.arithmetic.quadratic.QuadraticCandidates
import com.eignex.klause.arithmetic.quadratic.QuadraticCertification
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticModel
import com.eignex.klause.arithmetic.quadratic.QuadraticRow
import com.eignex.klause.arithmetic.quadratic.QuadraticRowRelation
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction

internal fun QuadraticCandidates.activeRowGuesses(model: QuadraticModel, point: List<Double>): List<List<Int>> =
    buildList {
        proposeActiveRows(model, point)?.let(::add)
        add(emptyList())
        for (row in model.rows.indices.take(QUADRATIC_ACTIVE_ROW_GUESSES)) add(listOf(row))
    }.distinct()

@InternalKlauseApi
fun tryConvexCompactOptimum(
    model: QuadraticModel,
    control: QuadraticControl,
): CheckedQuadraticOptimum? {
    val candidates = QuadraticCandidates(control)
    val checker = QuadraticCertification(control)
    return candidates.solveConvexExact(model, checker, QUADRATIC_ACTIVE_ROW_GUESSES)
}

@InternalKlauseApi
fun compactQuadraticModel(
    rows: List<QuadraticRow>,
    objective: Polynomial,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): QuadraticModel? {
    control.matrix(dimension)
    return buildQuadraticModel(objective, dimension, rows, arithmetic)
}

@InternalKlauseApi
fun compactAffineRows(
    atoms: List<PolynomialAtom>,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
): List<QuadraticRow>? {
    val rows = ArrayList<QuadraticRow>(atoms.size)
    for (atom in atoms) {
        arithmetic.step()
        rows += affineRow(atom, dimension, arithmetic) ?: return null
    }
    return rows
}

// Null for a disequality or a polynomial that is not affine.
internal fun affineRow(
    atom: PolynomialAtom,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
    coordinates: List<Int>? = null,
): QuadraticRow? {
    val relation = when (atom.relation) {
        PolynomialRelation.EQ -> QuadraticRowRelation.EQ
        PolynomialRelation.LE, PolynomialRelation.GE -> QuadraticRowRelation.LE
        PolynomialRelation.LT, PolynomialRelation.GT -> QuadraticRowRelation.LT
        PolynomialRelation.NE -> return null
    }
    val reverse = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
    // Full rows pay for polynomial negation. A projected premise charges each column and signs terms as it goes.
    val polynomial = if (reverse && coordinates == null) arithmetic.negate(atom.polynomial) else atom.polynomial
    val negateTerms = reverse && coordinates != null
    val coefficients = MutableList(dimension) {
        if (coordinates != null) arithmetic.step()
        BigFraction.ZERO
    }
    for (term in polynomial.terms) {
        arithmetic.step()
        if (term.monomial == Monomial.ONE) continue
        if (term.monomial.univariateDegree != 1) return null
        val variable = term.monomial.variableAt(0)
        val column = coordinates?.indexOf(variable) ?: variable
        if (column !in coefficients.indices) return null
        coefficients[column] += if (negateTerms) term.coefficient.negated() else term.coefficient
    }
    val constant = polynomial.coefficient(Monomial.ONE)
    return QuadraticRow(coefficients, if (negateTerms) constant else constant.negated(), relation)
}

@InternalKlauseApi
fun verifyExactAssignment(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression?,
    boolCount: Int,
    assignment: QfNraAssignment,
    expectedObjective: BigFraction?,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
) {
    val coordinates = assignment.reals.withIndex().associate { it.index to it.value }
    val source = PolynomialFormula.normalize(formula, arithmetic)
    val atoms = IntArray(source.atoms.size) { index ->
        arithmetic.step()
        val atom = source.atoms[index]
        if (atom.holds(algebraic.sign(algebraic.evaluate(atom.polynomial, coordinates)))) PolynomialFormula.TRUE
        else PolynomialFormula.FALSE
    }
    val truth = IntArray(boolCount) {
        arithmetic.step()
        if (assignment.boolValue(it)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
    }
    check(source.truth(truth, atoms, arithmetic) == PolynomialFormula.TRUE)
    if (objective != null && expectedObjective != null) {
        val originalObjective = expandedPolynomial(objective, arithmetic)
        check(algebraic.compare(
            algebraic.evaluate(originalObjective, coordinates), algebraic.rational(expectedObjective),
        ) == 0)
    }
}

@InternalKlauseApi
fun expandedPolynomial(
    expression: PolynomialExpression,
    arithmetic: PolynomialArithmetic,
    fixed: Map<Int, BigFraction> = emptyMap(),
): Polynomial =
    PolynomialFormula.normalize(
        PolynomialRealFormula.Atom(
            expression, PolynomialRelation.EQ, PolynomialExpression.Constant.of(BIG_ZERO),
        ),
        arithmetic,
        fixed,
        sharePredicates = false,
    ).atoms.single().polynomial

@InternalKlauseApi
fun polynomialQuadraticModel(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    dimension: Int,
    bools: Map<Int, Boolean>,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): QuadraticModel? {
    control.matrix(dimension)
    val rows = affineRows(formula, dimension, bools, arithmetic) ?: return null
    val polynomial = expandedPolynomial(objective, arithmetic)
    return buildQuadraticModel(polynomial, dimension, rows, arithmetic)
}

internal inline fun buildQuadraticModel(
    polynomial: Polynomial,
    dimension: Int,
    rows: List<QuadraticRow>,
    arithmetic: PolynomialArithmetic,
    chargeCell: () -> Unit = {},
    column: (Int) -> Int = { it },
): QuadraticModel? {
    val linear = MutableList(dimension) {
        chargeCell()
        BigFraction.ZERO
    }
    val hessian = List(dimension) {
        chargeCell()
        MutableList(dimension) {
            chargeCell()
            BigFraction.ZERO
        }
    }
    for (term in polynomial.terms) {
        arithmetic.step()
        val monomial = term.monomial
        if (monomial.variableCount == 0) continue
        val i = column(monomial.variableAt(0))
        if (i !in linear.indices) return null
        when {
            monomial.univariateDegree == 1 -> linear[i] += term.coefficient
            monomial.univariateDegree == 2 -> hessian[i][i] += term.coefficient * BigFraction.ofLong(2)
            monomial.variableCount == 2 && monomial.degreeAt(0) == 1 && monomial.degreeAt(1) == 1 -> {
                val j = column(monomial.variableAt(1))
                if (j !in linear.indices) return null
                hessian[i][j] += term.coefficient
                hessian[j][i] += term.coefficient
            }
            else -> return null
        }
    }
    return QuadraticModel(linear, hessian, polynomial.coefficient(Monomial.ONE), rows)
}

private fun affineRows(
    formula: PolynomialRealFormula,
    dimension: Int,
    bools: Map<Int, Boolean>,
    arithmetic: PolynomialArithmetic,
): List<QuadraticRow>? {
    val pending = ArrayDeque<PolynomialRealFormula>()
    pending += formula
    val rows = mutableListOf<QuadraticRow>()
    while (pending.isNotEmpty()) {
        arithmetic.step()
        when (val node = pending.removeLast()) {
            is PolynomialRealFormula.And -> pending.addAll(node.operands)
            is PolynomialRealFormula.Constant -> if (!node.value) return null
            is PolynomialRealFormula.BooleanVariable -> if (bools[node.id.index] != true) return null
            is PolynomialRealFormula.Not -> {
                val variable = node.operand as? PolynomialRealFormula.BooleanVariable ?: return null
                if (bools[variable.id.index] != false) return null
            }
            is PolynomialRealFormula.Or, is PolynomialSelection, is PolynomialDistinct -> return null
            is PolynomialRealFormula.Atom -> {
                val atom = PolynomialFormula.normalize(node, arithmetic).atoms.single()
                rows += affineRow(atom, dimension, arithmetic) ?: return null
            }
        }
    }
    return rows
}
