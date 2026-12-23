package com.eignex.klause.solver.validation

import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

internal fun finiteWitnessVerifier(
    problem: BakedProblem,
    objective: LinearObjective?,
    cancellation: ExecutionControl = ExecutionControl.Never,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): CandidateVerifier<Sample, Double?> = finiteWitnessVerifier(
    problem, objective, Assumptions.None, cancellation, toleranceCheck,
)

internal fun finiteWitnessVerifier(
    problem: BakedProblem,
    objective: LinearObjective?,
    assumptions: Assumptions,
    cancellation: ExecutionControl = ExecutionControl.Never,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): CandidateVerifier<Sample, Double?> {
    val points = FinitePointCheck(problem)
    return CandidateVerifier { candidate ->
        verifyFiniteWitness(problem, objective, assumptions, cancellation, toleranceCheck, points, candidate)
    }
}

private fun verifyFiniteWitness(
    problem: BakedProblem,
    objective: LinearObjective?,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    toleranceCheck: ((Sample) -> Boolean)?,
    points: FinitePointCheck,
    candidate: Candidate<Sample, Double?>,
): Verification<Sample, Double?> {
    val sample = candidate.assignment
    val claimed = candidate.objective
    val certificate = sample.witnessCertificate
    if (certificate != null &&
        (!certificate.model.sameModel(ModelIdentity.of(problem)) || certificate.kind != EvidenceKind.Witness)
    ) {
        return Verification.Rejected("witness certificate belongs to a different model")
    }
    if (sample.numBoolVars != problem.numBoolVars || sample.numIntVars != problem.numIntVars) {
        return Verification.Rejected("assignment does not cover the model's discrete variables")
    }
    if (sample.numRealVars != problem.numRealVars ||
        (sample.exactReals == null &&
            (0 until sample.numRealVars).any { !sample.approximateRealValue(it).isFinite() })
    ) {
        return Verification.Rejected("assignment does not cover finite real coordinates")
    }
    checkSourceObligations(problem, sample, assumptions, cancellation, toleranceCheck, points)?.let { return it }
    if (claimed != null && !claimed.isFinite()) {
        return Verification.Rejected("non-finite objective $claimed")
    }
    val evaluated = if (claimed != null) objective?.evaluate(sample) else null
    val claimTol = objectiveClaimTolerance(
        problem.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance(),
    )
    return if (claimed != null && evaluated != null &&
        abs(claimed - evaluated) > claimTol * maxOf(1.0, abs(evaluated))
    ) {
        Verification.Rejected("objective is $evaluated, not the claimed $claimed")
    } else {
        Verification.Accepted(candidate)
    }
}

private fun checkSourceObligations(
    problem: BakedProblem,
    sample: Sample,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    toleranceCheck: ((Sample) -> Boolean)?,
    points: FinitePointCheck,
): Verification<Nothing, Nothing>? {
    when (val verdict = points.check(Candidate(sample, Unit), cancellation, assumptions)) {
        is Verification.Rejected -> return verdict
        is Verification.Indeterminate -> return verdict
        is Verification.Accepted -> Unit
    }
    if (problem.numRealVars > 0 && toleranceCheck != null) {
        val admitted = toleranceCheck(sample)
        if (cancellation()) return Verification.Indeterminate("source tolerance check cancelled")
        if (!admitted) return Verification.Rejected("source tolerance check refutes the assignment")
    } else {
        when (val verdict = verifyRealCoordinates(problem, sample)) {
            is Verification.Rejected -> return verdict
            is Verification.Indeterminate -> return verdict
            is Verification.Accepted -> Unit
        }
    }
    return null
}
