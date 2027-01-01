package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.numeric.ceilingDouble
import com.eignex.util.numbers.BigFraction

internal class SourceObjectiveScore(reported: Double, val exact: BigFraction? = null) {
    val pruningBound: Double = exact?.ceilingDouble() ?: reported
    val display: Double = exact?.toDouble()?.takeIf { it.isFinite() } ?: pruningBound
}

@InternalKlauseApi
fun exactSourceObjective(
    objective: LinearObjective,
    sample: Sample,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): BigFraction? {
    (toleranceCheck as? FiniteSourceAcceptance)?.objective?.let { return it(sample) }
    // Under tolerance semantics the float reals are the values, so the score is their exact sum.
    val floatReals = if (toleranceCheck == null) null else sample.reals.map { BigFraction.ofDouble(it) }
    val exactReals = sample.exactReals ?: floatReals?.filterNotNull()?.takeIf { it.size == sample.numRealVars }
    if (objective.realCoefficientValues.any { it != 0.0 } && exactReals == null) return null
    var exact = BigFraction.ofLong(objective.constant)
    for (i in 0 until minOf(objective.boolWeightValues.size, sample.numBoolVars)) {
        if (sample.boolValue(i)) exact += BigFraction.ofLong(objective.boolWeightValues[i])
    }
    for (i in 0 until minOf(objective.intCoefficientValues.size, sample.numIntVars)) {
        exact += BigFraction.ofLong(objective.intCoefficientValues[i]) * BigFraction.ofLong(sample.intValue(i))
    }
    if (exactReals != null) {
        for (i in 0 until minOf(objective.realCoefficientValues.size, exactReals.size)) {
            val coefficient = BigFraction.ofDouble(objective.realCoefficientValues[i]) ?: return null
            exact += coefficient * exactReals[i]
        }
    }
    return exact
}

// Admission for any producer's minimization incumbent. A NaN score compares false against every bound, so an
// unguarded incumbent would never be replaced. With LP-only continuous columns, a proposal must carry certified
// reals (or pass the tolerance check); its integer part alone is neither complete nor sound.
internal fun sampleAdmission(
    problem: Problem,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): CandidateVerifier<Sample, Double> = CandidateVerifier { candidate ->
    val certified = candidate.assignment.exactReals?.size ?: 0

    // Tolerance semantics admit float reals the front end's source check accepts; certified reals need no check.
    fun tolerated() = toleranceCheck != null && candidate.assignment.numRealVars == problem.numRealVars &&
        toleranceCheck(candidate.assignment)
    when {
        !candidate.objective.isFinite() -> Verification.Rejected("non-finite objective ${candidate.objective}")

        problem.numRealVars > 0 && certified < problem.numRealVars && !tolerated() ->
            Verification.Rejected("$certified of ${problem.numRealVars} real values certified")

        else -> Verification.Accepted(candidate)
    }
}

// Only a strict decrease installs.
internal fun minimizingSampleExchange(
    problem: Problem,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): IncumbentExchange<Sample, SourceObjectiveScore> {
    val admission = sampleAdmission(problem, toleranceCheck)
    return IncumbentExchange(
        improves = { candidate, standing ->
            if (candidate.exact != null && standing.exact != null) {
                candidate.exact < standing.exact
            } else {
                candidate.display < standing.display
            }
        },
        verifier = CandidateVerifier { candidate ->
            admission.verify(Candidate(candidate.assignment, candidate.objective.display)).refusal()
                ?: Verification.Accepted(candidate)
        },
    )
}
