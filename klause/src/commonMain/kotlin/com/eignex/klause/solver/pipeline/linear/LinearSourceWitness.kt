package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.LinearSourceSemanticsChecker
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.util.ExecutionControl

internal fun SourceProofContext.linearWitnessVerifier(
    cancellation: ExecutionControl,
): CandidateVerifier<Sample, Double?> = CandidateVerifier { candidate ->
    checkWitness(candidate.assignment, cancellation).refusal() ?: Verification.Accepted(candidate)
}

// Checks the point against the captured affine rows, then against whatever else the source declares.
internal fun SourceProofContext.checkWitness(sample: Sample, cancellation: ExecutionControl): SourceEvidenceCheck {
    val affine = LinearSourceSemanticsChecker(coordinates, premises.values.toList(), objective, objectiveConstant)
        .witness(sample, scope, cancellation)
    if (affine != SourceEvidenceCheck.Checked) return affine
    return semanticsChecker?.witness(sample, scope, cancellation) ?: affine
}
