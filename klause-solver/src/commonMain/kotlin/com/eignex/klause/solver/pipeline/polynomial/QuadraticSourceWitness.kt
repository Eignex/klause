package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.polynomial
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.RetainedArithmeticCursor
import com.eignex.klause.util.work.resumeOwned
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong

internal fun checkQuadraticSourceWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): SourceEvidenceCheck = prepareQuadraticSourceWitness(
    plan, point, cancellation, limits, tuning,
).finish()

internal fun prepareQuadraticSourceWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    cancellation: ExecutionControl,
    limits: PolynomialLimits,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): RetainedArithmeticCursor<SourceEvidenceCheck> = prepareWitnessCheck(
    "quadratic source", cancellation, limits, tuning,
) { scope ->
    if (point.numBoolVars != plan.sourceBoolCount || point.numIntVars != plan.sourceIntCount ||
        point.numRealVars != plan.sourceRealCount
    ) SourceEvidenceCheck.Rejected("quadratic witness has different source coordinates")
    else when (val source = plan.originalSource) {
        is PolynomialRealProblem -> resumeOwned(
            prepareProjectedPolynomialWitness(source, point, cancellation, limits, tuning),
            scope.own,
        )
        is NonlinearIntegerProblem -> checkQuadraticIntegerWitness(source, point, scope)
        is Problem -> {
            val projection = (plan.execution as? PreparedExecution.NonlinearInteger)?.projection
            if (projection != null) {
                val formula = projection.formulaOrNull
                    ?: return@prepareWitnessCheck SourceEvidenceCheck.Unavailable(
                        "numerical nonlinear integer projection has no exact polynomial formula",
                    )
                checkQuadraticIntegerWitness(formula, point, scope)
            } else checkQuadraticIrWitness(plan, point, scope)
        }
        else -> SourceEvidenceCheck.Unavailable("quadratic source has no installed witness checker")
    }
}

private suspend fun SequenceScope<SourceEvidenceCheck?>.checkQuadraticIntegerWitness(
    source: NonlinearIntegerProblem,
    point: Sample,
    scope: PolynomialWitnessScope,
): SourceEvidenceCheck {
    val algebraic = AlgebraicArithmetic(scope.arithmetic)
    val reals = exactQuadraticReals(point, algebraic)
        ?: return SourceEvidenceCheck.Unavailable("quadratic witness has no exact real coordinates")
    val values = source.realCoordinates.withIndex().associate { it.value to reals[it.index] }.toMutableMap()
    for ((id, column) in source.integerCoordinates.withIndex()) {
        scope.arithmetic.step()
        values[column] = algebraic.rational(BigFraction.ofInteger(point.exactIntValue(id)))
    }
    return checkProjectedPolynomialFormula(source.formula, source.boolCount, source.numericCount,
        point.bools, values, scope)
}

private suspend fun SequenceScope<SourceEvidenceCheck?>.checkQuadraticIrWitness(
    plan: PreparedSourcePlan,
    point: Sample,
    scope: PolynomialWitnessScope,
): SourceEvidenceCheck {
    val model = plan.execution.polynomial?.completion
        ?: return SourceEvidenceCheck.Unavailable("quadratic source has no retained polynomial completion")
    if (point.exactInts?.any { !it.fitsLong() } == true) {
        return SourceEvidenceCheck.Rejected("quadratic finite source integer is outside its declared range")
    }
    val discrete = Sample(point.bools, point.ints)
    when (val checked = model.finitePointCheck(plan.finiteFactorProjections, scope.cancellation)
        .check(Candidate(discrete, Unit), scope.cancellation)) {
        is Verification.Rejected -> return SourceEvidenceCheck.Rejected(checked.reason)
        is Verification.Indeterminate -> return SourceEvidenceCheck.Unavailable(checked.reason)
        is Verification.Accepted -> Unit
    }
    val algebraic = AlgebraicArithmetic(scope.arithmetic)
    val reals = exactQuadraticReals(point, algebraic)
        ?: return SourceEvidenceCheck.Unavailable("quadratic witness has no exact real coordinates")
    val values = reals.withIndex().associate { it.index to it.value }.toMutableMap()
    for ((id, column) in model.integerColumns) {
        scope.arithmetic.step()
        values[column] = algebraic.rational(BigFraction.ofInteger(point.exactIntValue(id)))
    }
    val service = model.serviceOrNull
        ?: return SourceEvidenceCheck.Unavailable("numerical polynomial source has no exact formula")
    return checkProjectedPolynomialFormula(service.formula, service.boolCount, service.realCount,
        point.bools, values, scope)
}

internal fun exactQuadraticReals(point: Sample, arithmetic: AlgebraicArithmetic): List<AlgebraicReal>? =
    point.algebraicReals ?: point.exactReals?.map(arithmetic::rational)
        ?: if (point.numRealVars == 0) emptyList() else null
