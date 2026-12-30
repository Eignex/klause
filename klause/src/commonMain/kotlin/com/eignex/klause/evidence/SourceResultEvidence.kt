package com.eignex.klause.evidence

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.latched
import com.eignex.klause.util.stoppedAfter

/** Optional immutable evidence retained by a completed solver result. */
class SourceResultEvidence(
    /** Original revision, assumptions, declared semantics and objective scope. */
    val scope: SourceScope,
    derivations: List<SourceEvidence>,
) {
    private val capturedDerivations = derivations.toList()

    /** Captured checkable claims; unavailable capture is represented explicitly in its derivation. */
    val derivations: List<SourceEvidence> get() = capturedDerivations.toList()

    /** Check the actual requested result claim rather than trusting a producer's completion label. */
    fun verify(
        claim: SourceClaim,
        context: SourceProofContext,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceEvidenceCheck {
        if (scope != context.scope || capturedDerivations.any { it.scope != scope }) {
            return SourceEvidenceCheck.Rejected("completed result evidence has mismatched original-source scopes")
        }
        val limited = cancellation.latched()
        val verifier = SourceEvidenceVerifier(context)
        var mismatch: SourceEvidenceCheck? = null
        var unavailable: SourceEvidenceCheck.Unavailable? = null
        for (evidence in capturedDerivations) {
            if (limited.stoppedAfter()) return SourceEvidenceCheck.Unavailable("completed evidence checking cancelled")
            if (!sameSourceClaimKind(evidence.claim, claim)) continue
            when (val matching = matchSourceClaims(evidence.claim, claim, limited)) {
                SourceEvidenceCheck.Checked -> when (val checked = verifier.verify(evidence, limited)) {
                    SourceEvidenceCheck.Checked -> return checked
                    is SourceEvidenceCheck.Rejected -> return checked
                    is SourceEvidenceCheck.Unavailable -> unavailable = checked
                }
                is SourceEvidenceCheck.Unavailable -> unavailable = matching
                is SourceEvidenceCheck.Rejected -> mismatch = matching
            }
        }
        return unavailable ?: mismatch
            ?: SourceEvidenceCheck.Unavailable("completed result has no derivation for the requested claim")
    }
}
