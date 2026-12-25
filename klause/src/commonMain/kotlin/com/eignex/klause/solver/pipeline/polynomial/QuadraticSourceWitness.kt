package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.polynomial
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.resumeOwned
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong

internal fun checkQuadraticSourceWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): SourceEvidenceCheck = prepareQuadraticSourceWitness(
    plan, point, cancellation, limits, bnbTuning, lpEngineTuning,
).finish()

internal fun prepareQuadraticSourceWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): RetainedArithmeticCursor<SourceEvidenceCheck> = RetainedArithmeticCursor { own ->
    sequence {
        val verdict = try {
            val arithmetic = PolynomialArithmetic(cancellation, limits)
            arithmetic.step()
            if (point.numBoolVars != plan.sourceBoolCount || point.numIntVars != plan.sourceIntCount ||
                point.numRealVars != plan.sourceRealCount
            ) SourceEvidenceCheck.Rejected("quadratic witness has different source coordinates")
            else when (val source = plan.originalSource) {
                is PolynomialRealProblem -> resumeOwned(
                    prepareProjectedPolynomialWitness(source, point, cancellation, limits, bnbTuning, lpEngineTuning),
                    own,
                )
                is NonlinearIntegerProblem -> checkQuadraticIntegerWitness(
                    source, point, cancellation, arithmetic, limits, own, bnbTuning, lpEngineTuning,
                )
                is Problem -> {
                    val projection = (plan.execution as? PreparedExecution.NonlinearInteger)?.projection
                    if (projection != null) {
                        checkQuadraticIntegerWitness(
                            projection.formula, point, cancellation, arithmetic, limits, own,
                            bnbTuning, lpEngineTuning,
                        )
                    } else checkQuadraticIrWitness(
                        plan, point, cancellation, arithmetic, limits, own, bnbTuning, lpEngineTuning,
                    )
                }
                else -> SourceEvidenceCheck.Unavailable("quadratic source has no installed witness checker")
            }
        } catch (_: PolynomialInterrupted) {
            SourceEvidenceCheck.Unavailable("quadratic source witness checking interrupted")
        } catch (_: PolynomialResourceLimit) {
            SourceEvidenceCheck.Unavailable("quadratic source witness checking exceeded representation limits")
        }
        yield(verdict)
    }.iterator()
}

private suspend fun SequenceScope<SourceEvidenceCheck?>.checkQuadraticIntegerWitness(
    source: NonlinearIntegerProblem,
    point: Sample,
    cancellation: ExecutionControl,
    arithmetic: PolynomialArithmetic,
    limits: PolynomialLimits,
    own: (AutoCloseable?) -> Unit,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): SourceEvidenceCheck {
    val algebraic = AlgebraicArithmetic(arithmetic)
    val reals = exactQuadraticReals(point, algebraic)
        ?: return SourceEvidenceCheck.Unavailable("quadratic witness has no exact real coordinates")
    val values = source.realCoordinates.withIndex().associate { it.value to reals[it.index] }.toMutableMap()
    for ((id, column) in source.integerCoordinates.withIndex()) {
        arithmetic.step()
        values[column] = algebraic.rational(BigFraction.of(point.exactIntValue(id), BIG_ONE))
    }
    return checkProjectedPolynomialFormula(source.formula, source.boolCount, source.numericCount,
        point.bools, values, cancellation, arithmetic, limits, own, bnbTuning, lpEngineTuning)
}

private suspend fun SequenceScope<SourceEvidenceCheck?>.checkQuadraticIrWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    cancellation: ExecutionControl,
    arithmetic: PolynomialArithmetic,
    limits: PolynomialLimits,
    own: (AutoCloseable?) -> Unit,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): SourceEvidenceCheck {
    val model = plan.execution.polynomial?.completion
        ?: return SourceEvidenceCheck.Unavailable("quadratic source has no retained polynomial completion")
    if (point.exactInts?.any { !it.fitsLong() } == true) {
        return SourceEvidenceCheck.Rejected("quadratic finite source integer is outside its declared range")
    }
    val discrete = Sample(point.bools, point.ints)
    when (val checked = model.finitePointCheck(plan.finiteFactorProjections, cancellation)
        .check(Candidate(discrete, Unit), cancellation)) {
        is Verification.Rejected -> return SourceEvidenceCheck.Rejected(checked.reason)
        is Verification.Indeterminate -> return SourceEvidenceCheck.Unavailable(checked.reason)
        is Verification.Accepted -> Unit
    }
    val algebraic = AlgebraicArithmetic(arithmetic)
    val reals = exactQuadraticReals(point, algebraic)
        ?: return SourceEvidenceCheck.Unavailable("quadratic witness has no exact real coordinates")
    val values = reals.withIndex().associate { it.index to it.value }.toMutableMap()
    for ((id, column) in model.integerColumns) {
        arithmetic.step()
        values[column] = algebraic.rational(BigFraction.of(point.exactIntValue(id), BIG_ONE))
    }
    return checkProjectedPolynomialFormula(model.service.formula, model.service.boolCount, model.service.realCount,
        point.bools, values, cancellation, arithmetic, limits, own, bnbTuning, lpEngineTuning)
}

internal fun exactQuadraticReals(point: Sample, arithmetic: AlgebraicArithmetic): List<AlgebraicReal>? =
    point.algebraicReals ?: point.exactReals?.map(arithmetic::rational)
        ?: if (point.numRealVars == 0) emptyList() else null
