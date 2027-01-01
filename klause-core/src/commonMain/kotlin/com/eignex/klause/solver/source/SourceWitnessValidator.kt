package com.eignex.klause.solver.source

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.util.ExecutionControl

// An additional exact original-source check in retained source coordinates.
@InternalKlauseApi
fun interface SourceWitnessValidator {
    fun validate(assignment: OpenTheoryAssignment, cancellation: ExecutionControl): SourceEvidenceCheck
}
