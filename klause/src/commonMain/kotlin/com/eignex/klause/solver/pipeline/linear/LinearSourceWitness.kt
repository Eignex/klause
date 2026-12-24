package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.util.ExecutionControl

internal fun SourceProofContext.linearWitnessVerifier(
    cancellation: ExecutionControl,
): CandidateVerifier<Sample, Double?> = CandidateVerifier { candidate ->
    val witness = SourceEvidence(scope, SourceClaim.Witness(candidate.assignment), SourceDerivation.SourceWitness)
    SourceEvidenceVerifier(withLinearAuthority()).verify(witness, cancellation).refusal()
        ?: Verification.Accepted(candidate)
}
