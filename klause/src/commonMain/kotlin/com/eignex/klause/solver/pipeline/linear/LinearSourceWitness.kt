package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.lp.optimization.checkWitness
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
