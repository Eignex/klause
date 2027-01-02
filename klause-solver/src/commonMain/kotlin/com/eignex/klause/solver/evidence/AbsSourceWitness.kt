package com.eignex.klause.solver.evidence

import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.solver.validation.checkExactRealRows
import com.eignex.klause.util.ExecutionControl
import kotlin.uuid.Uuid

internal fun Problem.hasCompleteAbsSource(): Boolean = factors.any { it is Abs && !it.isReal } &&
    factors.all { factor ->
        (factor is Abs && !factor.isReal) || when (factor.linearForm) {
            is LinearForm.Conjunction, is LinearForm.Disjunction -> true
            is LinearForm.Relaxation, null -> false
        }
    }

internal fun Problem.absSourceWitnessContext(
    objective: LinearObjective,
    cancellation: ExecutionControl,
): SourceProofContext? {
    if (cancellation() || !hasCompleteAbsSource()) return null
    val identity = Uuid.random().toString()
    val scope = SourceScope(SourceRevision(identity, "klause-ir-exact-v1"),
        objective = SourceObjective("$identity/objective", ObjectiveSense.MINIMIZE))
    return sourceProofContext(scope, objective, cancellation)
}

internal fun Problem.checkAbsSourceWitness(sample: Sample, cancellation: ExecutionControl): SourceEvidenceCheck {
    if (numRealVars > 0 && sample.exactReals == null) {
        return SourceEvidenceCheck.Unavailable("absolute value source requires rational real coordinates")
    }
    val point = ExactRealPoint(sample, sample.exactReals.orEmpty())
    for ((id, factor) in factors.withIndex()) {
        if (cancellation()) return SourceEvidenceCheck.Unavailable("original-source check cancelled")
        if (factor is Abs && !factor.isReal) {
            if (!factor.isSatisfied(sample::exactIntValue)) {
                return SourceEvidenceCheck.Rejected("original factor $id refutes the assignment")
            }
            continue
        }
        when (val verdict = checkExactRealRows(id, factor, point, cancellation)) {
            null, is Verification.Accepted -> Unit
            is Verification.Rejected -> return SourceEvidenceCheck.Rejected(verdict.reason)
            is Verification.Indeterminate -> return SourceEvidenceCheck.Unavailable(verdict.reason)
        }
    }
    return SourceEvidenceCheck.Checked
}
