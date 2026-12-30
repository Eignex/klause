package com.eignex.klause.theory.qfnra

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
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction

internal class ConvexPolynomialOptimum(
    val formula: PolynomialRealFormula,
    val objective: PolynomialExpression,
    val assignment: QfNraAssignment,
    val certificate: CheckedQuadraticOptimum,
    bools: Map<Int, Boolean>,
) {
    val bools = bools.toMap()
}

internal fun tryConvexPolynomialOptimum(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    realCount: Int,
    bools: Map<Int, Boolean>,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): ConvexPolynomialOptimum? {
    formula.requireVariableCounts(boolCount, realCount, arithmetic::step)
    require(bools.keys.all { it in 0 until boolCount })
    val algebraic = AlgebraicArithmetic(arithmetic)
    val conditioned = PolynomialBooleanCondition.apply(formula, bools, arithmetic::step)
    val model = polynomialQuadraticModel(conditioned, objective, realCount, bools, arithmetic, control) ?: return null
    val candidates = QuadraticCandidates(control)
    val checker = QuadraticCertification(control)
    val optimum = candidates.solveConvexExact(model, checker, QUADRATIC_ACTIVE_ROW_GUESSES) ?: return null
    val assignment = QfNraAssignment(
        BooleanArray(boolCount) {
            arithmetic.step()
            bools[it] ?: false
        },
        optimum.point.map(algebraic::rational),
    )
    verifyExactAssignment(formula, objective, boolCount, assignment, optimum.bound.value, arithmetic, algebraic)
    arithmetic.step()
    return ConvexPolynomialOptimum(formula, objective, assignment, optimum, bools)
}

internal fun QuadraticCandidates.activeRowGuesses(model: QuadraticModel, point: List<Double>): List<List<Int>> =
    buildList {
        proposeActiveRows(model, point)?.let(::add)
        add(emptyList())
        for (row in model.rows.indices.take(QUADRATIC_ACTIVE_ROW_GUESSES)) add(listOf(row))
    }.distinct()

internal fun tryConvexCompactOptimum(
    atoms: List<PolynomialAtom>,
    objective: Polynomial,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): CheckedQuadraticOptimum? {
    val model = compactQuadraticModel(atoms, objective, dimension, arithmetic, control) ?: return null
    val candidates = QuadraticCandidates(control)
    val checker = QuadraticCertification(control)
    return candidates.solveConvexExact(model, checker, QUADRATIC_ACTIVE_ROW_GUESSES)
}

internal fun compactQuadraticModel(
    atoms: List<PolynomialAtom>,
    objective: Polynomial,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): QuadraticModel? {
    control.matrix(dimension)
    val rows = compactAffineRows(atoms, dimension, arithmetic) ?: return null
    return buildQuadraticModel(objective, dimension, rows, arithmetic)
}

internal fun compactAffineRows(
    atoms: List<PolynomialAtom>,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
): List<QuadraticRow>? {
    val rows = ArrayList<QuadraticRow>(atoms.size)
    for (atom in atoms) {
        arithmetic.step()
        val relation = when (atom.relation) {
            PolynomialRelation.EQ -> QuadraticRowRelation.EQ
            PolynomialRelation.LE, PolynomialRelation.GE -> QuadraticRowRelation.LE
            PolynomialRelation.LT, PolynomialRelation.GT -> QuadraticRowRelation.LT
            PolynomialRelation.NE -> return null
        }
        var polynomial = atom.polynomial
        if (atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT) {
            polynomial = arithmetic.negate(polynomial)
        }
        val coefficients = affineCoefficients(polynomial, dimension, arithmetic) ?: return null
        rows += QuadraticRow(coefficients, polynomial.coefficient(Monomial.ONE).negated(), relation)
    }
    return rows
}

internal fun verifyExactAssignment(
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

internal fun expandedPolynomial(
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

internal fun polynomialQuadraticModel(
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

private fun buildQuadraticModel(
    polynomial: Polynomial,
    dimension: Int,
    rows: List<QuadraticRow>,
    arithmetic: PolynomialArithmetic,
): QuadraticModel? {
    val linear = MutableList(dimension) { BigFraction.ZERO }
    val hessian = List(dimension) { MutableList(dimension) { BigFraction.ZERO } }
    for (term in polynomial.terms) {
        arithmetic.step()
        val variables = term.monomial.variables
        val degree = variables.sumOf { term.monomial.exponent(it).toLong() }
        if (degree > 2 || variables.any { it >= dimension }) return null
        when {
            degree == 1L -> linear[variables.single()] += term.coefficient
            degree == 2L && variables.size == 1 -> hessian[variables.single()][variables.single()] +=
                term.coefficient * BigFraction.ofLong(2)
            degree == 2L -> {
                val (i, j) = variables
                hessian[i][j] += term.coefficient
                hessian[j][i] += term.coefficient
            }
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
                val relation = when (node.relation) {
                    PolynomialRelation.EQ -> QuadraticRowRelation.EQ
                    PolynomialRelation.LE, PolynomialRelation.GE -> QuadraticRowRelation.LE
                    PolynomialRelation.LT, PolynomialRelation.GT -> QuadraticRowRelation.LT
                    PolynomialRelation.NE -> return null
                }
                var polynomial = PolynomialFormula.normalize(node, arithmetic).atoms.single().polynomial
                if (node.relation == PolynomialRelation.GE || node.relation == PolynomialRelation.GT) {
                    polynomial = arithmetic.negate(polynomial)
                }
                val coefficients = affineCoefficients(polynomial, dimension, arithmetic) ?: return null
                rows += QuadraticRow(coefficients, polynomial.coefficient(Monomial.ONE).negated(), relation)
            }
        }
    }
    return rows
}

private fun affineCoefficients(
    polynomial: Polynomial,
    dimension: Int,
    arithmetic: PolynomialArithmetic,
): List<BigFraction>? {
    val coefficients = MutableList(dimension) { BigFraction.ZERO }
    for (term in polynomial.terms) {
        arithmetic.step()
        val variables = term.monomial.variables
        if (variables.isEmpty()) continue
        if (variables.size != 1 || term.monomial.exponent(variables.single()) != 1) return null
        val id = variables.single()
        if (id >= dimension) return null
        coefficients[id] += term.coefficient
    }
    return coefficients
}
