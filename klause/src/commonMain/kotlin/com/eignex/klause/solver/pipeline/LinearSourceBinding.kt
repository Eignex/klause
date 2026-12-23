package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.LinearSourceSemanticsChecker
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceSemanticsChecker
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.evidence.sourceProofContext
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.uuid.Uuid

internal fun OpenTheoryRequest.linearAuthorityContext(cancellation: ExecutionControl): SourceProofContext? {
    linearContext?.let { return it }
    val objective = objective ?: return null
    val original = preparedPlan.sourceModel ?: return null
    return original.linearAuthorityContext(
        objective,
        if (maximize) {
            ObjectiveSense.MAXIMIZE
        } else {
            ObjectiveSense.MINIMIZE
        },
        cancellation,
        numericalIndicators = true,
    )
}

internal fun Problem.linearAuthorityContext(
    objective: LinearObjective,
    sense: ObjectiveSense,
    cancellation: ExecutionControl,
    numericalIndicators: Boolean = false,
): SourceProofContext? {
    for (factor in factors) {
        if (cancellation()) return null
        val implied = if (numericalIndicators && factor is Linear && factor.isImplied) factor.guardedForm else null
        val form = implied ?: (factor.linearForm as? LinearForm.Conjunction) ?: return null
        val fixedBool = if (implied != null) Lit.variable((factor as Linear).activatorLit) else -1
        for (row in form.rows) {
            if (row.relation == LinearOp.NE ||
                (row.relation == LinearOp.EQ && row.activator != LinearRow.ALWAYS)
            ) {
                return null
            }
            val booleans = linkedSetOf<Int>()
            if (row.activator != LinearRow.ALWAYS && row.activator != fixedBool) booleans += row.activator
            for (id in 0 until row.size) {
                if (Term.isBool(row.ref(id))) {
                    val v = Lit.variable(Term.lit(row.ref(id)))
                    if (v != fixedBool) booleans += v
                }
            }
            if (booleans.size > 8) return null
        }
    }
    val identity = Uuid.random().toString()
    val scope = SourceScope(
        SourceRevision(identity, "klause-ir-exact-v1"),
        objective = SourceObjective("$identity/objective", sense),
    )
    val captured = sourceProofContext(scope, objective, cancellation)?.view(checker = null) ?: return null
    return captured.view(checker = BoundLinearSourceChecker(this, captured))
}

internal sealed interface CheckedAffinePoint {
    val context: SourceProofContext
    val sample: Sample
}

internal fun checkInheritedWitness(proof: CheckedAffinePoint, cancellation: ExecutionControl): SourceEvidenceCheck =
    when (val checker = proof.context.semanticsChecker) {
        is BoundLinearSourceChecker -> checker.witnessAfterAffine(proof, cancellation)
        null -> SourceEvidenceCheck.Checked
        else -> checker.witness(proof.sample, proof.context.scope, cancellation)
    }

private class BoundLinearSourceChecker(
    private val source: Problem,
    private val captured: SourceProofContext,
) : SourceSemanticsChecker {
    private val affine = LinearSourceSemanticsChecker(
        captured.coordinates,
        captured.premises.values.toList(),
        captured.objective,
        captured.objectiveConstant,
    )

    override fun witness(sample: Sample, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck {
        val checked = affine.witness(sample, scope, cancellation)
        return if (checked == SourceEvidenceCheck.Checked) integerDomains(sample, cancellation) else checked
    }

    fun witnessAfterAffine(proof: CheckedAffinePoint, cancellation: ExecutionControl): SourceEvidenceCheck {
        val context = proof.context
        if (context.semanticsChecker !== this || context.scope.revision != captured.scope.revision ||
            context.scope.objective != captured.scope.objective ||
            !context.scope.condition.implies(captured.scope.condition) || !context.hasSameLinearData(captured)) {
            return SourceEvidenceCheck.Rejected("affine witness proof belongs to another source scope")
        }
        cancellation.charge(source.numIntVars.toLong())
        return integerDomains(proof.sample, cancellation)
    }

    private fun integerDomains(sample: Sample, cancellation: ExecutionControl): SourceEvidenceCheck {
        for (id in 0 until source.numIntVars) {
            if (cancellation()) return SourceEvidenceCheck.Unavailable("affine source check cancelled")
            val domain = source.intDomainOrNull(id) ?: continue
            val value = sample.exactIntValue(id)
            if (!value.fitsLong() || value.toLongExact() !in domain) {
                return SourceEvidenceCheck.Rejected("integer value is outside its original declared set")
            }
        }
        return SourceEvidenceCheck.Checked
    }

    override fun objectiveEquals(
        sample: Sample,
        value: SourceValue,
        scope: SourceScope,
        cancellation: ExecutionControl,
    ): SourceEvidenceCheck = affine.objectiveEquals(sample, value, scope, cancellation)

    override fun ray(claim: SourceClaim.Ray, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck {
        val checked = witness(claim.sample, scope, cancellation)
        return if (checked == SourceEvidenceCheck.Checked) affine.ray(claim, scope, cancellation) else checked
    }
}
