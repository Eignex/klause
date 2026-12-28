package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.prepareSampleCheck
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.awaitNext
import com.eignex.klause.util.awaitResult
import com.eignex.util.numbers.BigFraction

internal fun prepareProjectedPolynomialWitness(
    source: PolynomialRealProblem,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): RetainedArithmeticCursor<SourceEvidenceCheck> = prepareWitnessCheck(
    "projected polynomial", cancellation, limits, bnbTuning, lpEngineTuning,
) { scope ->
    if (point.numBoolVars != source.sourceBoolCount || point.numIntVars != 0 ||
        point.numRealVars != source.sourceRealCount
    ) return@prepareWitnessCheck SourceEvidenceCheck.Rejected("polynomial witness has different source coordinates")
    val reals = exactQuadraticReals(point, AlgebraicArithmetic(scope.arithmetic))
        ?: return@prepareWitnessCheck SourceEvidenceCheck.Unavailable(
            "polynomial witness has no exact source coordinates",
        )
    checkProjectedPolynomialFormula(source.formula, source.totalBoolCount, source.totalRealCount,
        point.bools, reals.withIndex().associate { it.index to it.value }, scope)
}

// What one exact witness check runs under. A query it opens belongs to own until it is decided.
internal class PolynomialWitnessScope(
    val cancellation: ExecutionControl,
    val limits: PolynomialLimits,
    val bnbTuning: BnbTuning,
    val lpEngineTuning: LpEngineTuning,
    val own: (AutoCloseable?) -> Unit,
) {
    val arithmetic = PolynomialArithmetic(cancellation, limits)
}

internal fun prepareWitnessCheck(
    subject: String,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    bnbTuning: BnbTuning,
    lpEngineTuning: LpEngineTuning,
    decide: suspend SequenceScope<SourceEvidenceCheck?>.(PolynomialWitnessScope) -> SourceEvidenceCheck,
): RetainedArithmeticCursor<SourceEvidenceCheck> = RetainedArithmeticCursor { own ->
    sequence {
        val verdict = try {
            val scope = PolynomialWitnessScope(cancellation, limits, bnbTuning, lpEngineTuning, own)
            scope.arithmetic.step()
            decide(scope)
        } catch (_: PolynomialInterrupted) {
            SourceEvidenceCheck.Unavailable("$subject witness checking interrupted")
        } catch (_: PolynomialResourceLimit) {
            SourceEvidenceCheck.Unavailable("$subject witness checking exceeded representation limits")
        }
        yield(verdict)
    }.iterator()
}

internal suspend fun SequenceScope<SourceEvidenceCheck?>.checkProjectedPolynomialFormula(
    formula: PolynomialRealFormula,
    boolCount: Int,
    realCount: Int,
    booleans: BooleanArray,
    values: Map<Int, AlgebraicReal>,
    scope: PolynomialWitnessScope,
): SourceEvidenceCheck {
    val arithmetic = scope.arithmetic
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
            val checked = awaitResult(prepareSampleCheck(normalized, values, boolCount, arithmetic, algebraic))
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
        QfNraParams(
            cancellation = scope.cancellation, polynomialLimits = scope.limits,
            bnbTuning = scope.bnbTuning, lpEngineTuning = scope.lpEngineTuning,
        ),
        PolynomialCondition(bools, fixed, fixed),
    )
    scope.own(query)
    val checked = awaitNext { query.next() }
    scope.own(null)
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
