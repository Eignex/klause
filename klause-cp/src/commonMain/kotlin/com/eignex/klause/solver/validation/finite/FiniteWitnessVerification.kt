package com.eignex.klause.solver.validation.finite

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.objectiveClaimTolerance
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.solver.validation.workingFeasibilityTolerance
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

@InternalKlauseApi
fun finiteWitnessVerifier(
    problem: BakedProblem,
    objective: LinearObjective?,
    cancellation: ExecutionControl = ExecutionControl.Never,
    toleranceCheck: ((Sample) -> Boolean)? = null,
    assumptions: Assumptions = Assumptions.None,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): CandidateVerifier<Sample, Double?> {
    val points = FinitePointCheck(problem)
    return CandidateVerifier { candidate ->
        verifyFiniteWitness(
            problem, objective, assumptions, cancellation, toleranceCheck, points, realArithmetic, candidate,
        )
    }
}

@Suppress("LongParameterList")
private fun verifyFiniteWitness(
    problem: BakedProblem,
    objective: LinearObjective?,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    toleranceCheck: ((Sample) -> Boolean)?,
    points: FinitePointCheck,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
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
    checkSourceObligations(problem, sample, assumptions, cancellation, toleranceCheck, points, realArithmetic)
        ?.let { return it }
    if (claimed != null && !claimed.isFinite()) {
        return Verification.Rejected("non-finite objective $claimed")
    }
    val evaluated = if (claimed != null) objective?.evaluate(sample) else null
    val claimTol = objectiveClaimTolerance(
        problem.semantics.effective.feasibilityTolerance.workingFeasibilityTolerance(),
    )
    return if (claimed != null && evaluated != null &&
        abs(claimed - evaluated) > claimTol * maxOf(1.0, abs(evaluated))
    ) {
        Verification.Rejected("objective is $evaluated, not the claimed $claimed")
    } else {
        Verification.Accepted(candidate)
    }
}

@Suppress("LongParameterList")
private fun checkSourceObligations(
    problem: BakedProblem,
    sample: Sample,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    toleranceCheck: ((Sample) -> Boolean)?,
    points: FinitePointCheck,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
): Verification<Nothing, Nothing>? {
    points.check(Candidate(sample, Unit), cancellation, assumptions).refusal()?.let { return it }
    if (problem.numRealVars > 0 && toleranceCheck != null) {
        val admitted = toleranceCheck(sample)
        if (cancellation()) return Verification.Indeterminate("source tolerance check cancelled")
        if (!admitted) return Verification.Rejected("source tolerance check refutes the assignment")
    } else {
        verifyRealCoordinates(problem, sample, realArithmetic = realArithmetic).refusal()?.let { return it }
    }
    return null
}
