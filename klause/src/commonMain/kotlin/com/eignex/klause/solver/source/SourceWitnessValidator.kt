package com.eignex.klause.solver.source

import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.util.ExecutionControl

/** An additional exact original-source check in retained source coordinates. */
internal fun interface SourceWitnessValidator {
    /** Check one complete candidate; unavailable checking cannot justify a witness or terminal claim. */
    fun validate(assignment: OpenTheoryAssignment, cancellation: ExecutionControl): SourceEvidenceCheck
}
