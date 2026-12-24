package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl

internal fun SourceProofContext.linearWitnessVerifier(
    cancellation: ExecutionControl,
): CandidateVerifier<Sample, Double?> = CandidateVerifier { candidate ->
    val witness = SourceEvidence(scope, SourceClaim.Witness(candidate.assignment), SourceDerivation.SourceWitness)
    when (val checked = SourceEvidenceVerifier(withLinearAuthority()).verify(witness, cancellation)) {
        SourceEvidenceCheck.Checked -> Verification.Accepted(candidate)
        is SourceEvidenceCheck.Rejected -> Verification.Rejected(checked.reason)
        is SourceEvidenceCheck.Unavailable -> Verification.Indeterminate(checked.reason)
    }
}
