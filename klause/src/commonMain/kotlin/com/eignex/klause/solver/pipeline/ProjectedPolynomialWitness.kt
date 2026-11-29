package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.prepareSampleCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.util.numbers.BigFraction

internal fun checkProjectedPolynomialWitness(
    source: PolynomialRealProblem,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits = PolynomialLimits(),
): SourceEvidenceCheck = prepareProjectedPolynomialWitness(source, point, cancellation, limits).finish()

internal fun prepareProjectedPolynomialWitness(
    source: PolynomialRealProblem,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
): RetainedArithmeticCursor<SourceEvidenceCheck> = RetainedArithmeticCursor { own ->
    sequence {
        val verdict = try {
            val arithmetic = PolynomialArithmetic(cancellation, limits)
            arithmetic.step()
            if (point.numBoolVars != source.sourceBoolCount || point.numIntVars != 0 ||
                point.numRealVars != source.sourceRealCount
            ) {
                SourceEvidenceCheck.Rejected("polynomial witness has different source coordinates")
            } else {
                projectedPolynomialPoint(source, point, cancellation, arithmetic, limits, own)
            }
        } catch (_: PolynomialInterrupted) {
            SourceEvidenceCheck.Unavailable("projected polynomial witness checking interrupted")
        } catch (_: PolynomialResourceLimit) {
            SourceEvidenceCheck.Unavailable("projected polynomial witness checking exceeded representation limits")
        }
        yield(verdict)
    }.iterator()
}

private suspend fun SequenceScope<SourceEvidenceCheck?>.projectedPolynomialPoint(
    source: PolynomialRealProblem,
    point: Sample,
    cancellation: ExecutionControl,
    arithmetic: PolynomialArithmetic,
    limits: PolynomialLimits,
    own: (AutoCloseable?) -> Unit,
): SourceEvidenceCheck {
    val algebraic = AlgebraicArithmetic(arithmetic)
    val values = point.algebraicReals ?: point.exactReals?.map(algebraic::rational)
        ?: if (source.sourceRealCount == 0) emptyList() else {
            return SourceEvidenceCheck.Unavailable("polynomial witness has no exact source coordinates")
        }
    return checkProjectedPolynomialFormula(source.formula, source.totalBoolCount, source.totalRealCount,
        point.bools, values.withIndex().associate { it.index to it.value }, cancellation, arithmetic, limits, own)
}

internal suspend fun SequenceScope<SourceEvidenceCheck?>.checkProjectedPolynomialFormula(
    formula: PolynomialRealFormula,
    boolCount: Int,
    realCount: Int,
    booleans: BooleanArray,
    values: Map<Int, AlgebraicReal>,
    cancellation: ExecutionControl,
    arithmetic: PolynomialArithmetic,
    limits: PolynomialLimits,
    own: (AutoCloseable?) -> Unit,
): SourceEvidenceCheck {
    val algebraic = AlgebraicArithmetic(arithmetic)
    val fixed = mutableMapOf<Int, BigFraction>()
    for ((id, value) in values) {
        arithmetic.step()
        require(id in 0 until realCount)
        value.rational?.let { fixed[id] = it }
    }
    val bools = booleans.indices.associateWith {
        arithmetic.step()
        booleans[it]
    }
    if (values.size == realCount) {
        try {
            val normalized = arithmetic.execution.operation {
                val conditioned = PolynomialCondition(bools).apply(formula, boolCount, realCount, arithmetic::step)
                PolynomialFormula.normalize(conditioned, arithmetic, fixed)
            }
            val checking = prepareSampleCheck(normalized, values, boolCount, arithmetic, algebraic)
            var checked = checking.next()
            while (checked == null) {
                yield(null)
                checked = checking.next()
            }
            return if (checked.assignment == null) {
                SourceEvidenceCheck.Rejected("polynomial source point has no feasible lowering extension")
            } else SourceEvidenceCheck.Checked
        } catch (_: PolynomialResourceLimit) {
            // Conditioning can simplify an equality before evaluating its algebraic operands.
        }
    }
    val terms = mutableListOf(formula)
    for ((id, value) in values) {
        arithmetic.step()
        if (value.rational == null) terms.addAll(polynomialRootCondition(id, value, arithmetic))
    }
    val query = QfNraQuery(
        PolynomialRealFormula.And(terms), boolCount, realCount,
        QfNraParams(cancellation = cancellation, polynomialLimits = limits),
        PolynomialCondition(bools, fixed, fixed),
    )
    own(query)
    var checked = query.next()
    while (checked == null) {
        yield(null)
        checked = query.next()
    }
    own(null)
    arithmetic.step()
    return when (checked) {
        is QfNraResult.Unsatisfiable ->
            SourceEvidenceCheck.Rejected("polynomial source point has no feasible lowering extension")
        is QfNraResult.Unknown ->
            SourceEvidenceCheck.Unavailable("projected polynomial witness checking incomplete: ${checked.reason}")
        is QfNraResult.Satisfiable -> {
            for ((id, value) in values) {
                if (algebraic.compare(value, checked.assignment.realValue(id)) != 0) {
                    return SourceEvidenceCheck.Rejected("polynomial extension changed the original source point")
                }
            }
            arithmetic.step()
            SourceEvidenceCheck.Checked
        }
    }
}

internal suspend fun SequenceScope<SourceEvidenceCheck?>.resumeSourceCheck(
    cursor: Iterator<SourceEvidenceCheck?>,
): SourceEvidenceCheck {
    while (true) {
        cursor.next()?.let { return it }
        yield(null)
    }
}

private fun polynomialRootCondition(
    id: Int,
    value: AlgebraicReal,
    arithmetic: PolynomialArithmetic,
): List<PolynomialRealFormula> {
    val variable = PolynomialExpression.Variable(SourceRealId(id))
    val coefficients = value.definingCoefficients
    val polynomial = if (value.definingPolynomial.sparse) {
        PolynomialExpression.Sum(buildList {
            value.definingPolynomial.forEachCoefficient { exponent, coefficient ->
                arithmetic.step()
                add(PolynomialExpression.Product(listOf(polynomialConstant(coefficient),
                    PolynomialExpression.Power(variable, exponent))))
            }
        })
    } else {
        var dense: PolynomialExpression = polynomialConstant(coefficients.last())
        for (index in coefficients.lastIndex - 1 downTo 0) {
            arithmetic.step()
            dense = PolynomialExpression.Sum(listOf(
                PolynomialExpression.Product(listOf(dense, variable)), polynomialConstant(coefficients[index]),
            ))
        }
        dense
    }
    return listOf(
        PolynomialRealFormula.Atom(polynomial, PolynomialRelation.EQ, polynomialConstant(BigFraction.ZERO)),
        PolynomialRealFormula.Atom(variable, PolynomialRelation.GT, polynomialConstant(value.lowerBound)),
        PolynomialRealFormula.Atom(variable, PolynomialRelation.LT, polynomialConstant(value.upperBound)),
    )
}

private fun polynomialConstant(value: BigFraction): PolynomialExpression.Constant =
    PolynomialExpression.Constant.of(value.num, value.den)
