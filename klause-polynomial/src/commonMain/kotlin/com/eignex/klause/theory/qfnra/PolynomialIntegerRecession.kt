package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.arithmetic.quadratic.QuadraticCandidates
import com.eignex.klause.arithmetic.quadratic.QuadraticCertification
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticModel
import com.eignex.klause.arithmetic.quadratic.QuadraticRow
import com.eignex.klause.arithmetic.quadratic.QuadraticRowRelation
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

// Whether an integral recession direction from [assignment] improves the objective without limit.
@InternalKlauseApi
fun hasPolynomialIntegerRecession(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    assignment: QfNraAssignment,
    integers: List<Int>,
    arithmetic: PolynomialArithmetic,
    control: QuadraticControl,
): Boolean {
    val algebraic = AlgebraicArithmetic(arithmetic)
    val base = assignment.reals.map { value ->
        value.rational ?: if (value.definingCoefficients.size == 2) {
            value.definingCoefficients[0].negated() * value.definingCoefficients[1].reciprocal()
        } else algebraic.exactInteger(value)?.let { BigFraction.ofInteger(it) } ?: return false
    }
    if (integers.any { !base[it].isInteger }) return false
    val bools = (0 until assignment.boolCount).associateWith(assignment::boolValue)
    val conditioned = PolynomialBooleanCondition.apply(formula, bools, arithmetic::step)
    val model = polynomialQuadraticModel(conditioned, objective, base.size, bools, arithmetic, control) ?: return false
    val rows = model.rows.map { row ->
        arithmetic.step()
        QuadraticRow(row.coefficients, BigFraction.ZERO,
            if (row.relation == QuadraticRowRelation.EQ) QuadraticRowRelation.EQ else QuadraticRowRelation.LE)
    }
    val checker = QuadraticCertification(control)
    val candidates = QuadraticCandidates(control)
    fun improves(direction: List<BigFraction>): Boolean {
        var scale = BIG_ONE
        for (id in integers) {
            arithmetic.step()
            scale *= direction[id].den
        }
        val scaled = direction.map {
            arithmetic.step()
            it * BigFraction.ofInteger(scale)
        }
        val certificate = checker.unbounded(model, base, scaled) ?: return false
        check(integers.all { certificate.direction[it].isInteger })
        arithmetic.step()
        return true
    }
    val targets = buildList {
        add(model.linear.map { it.negated() })
        for (id in base.indices) {
            for (sign in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
                arithmetic.step()
                add(List(base.size) { if (it == id) sign else BigFraction.ZERO })
            }
        }
    }
    for (target in targets) {
        arithmetic.step()
        if (improves(target)) return true
        val projection = QuadraticModel(
            target.map { it * BigFraction.ofLong(-2) },
            List(base.size) { i -> List(base.size) { j -> if (i == j) BigFraction.ofLong(2) else BigFraction.ZERO } },
            rows = rows,
        )
        for (active in candidates.activeRowGuesses(projection, target.map(BigFraction::toDouble))) {
            val stationary = candidates.stationary(projection, active) ?: continue
            if (improves(stationary.anchor)) return true
        }
    }
    return false
}
