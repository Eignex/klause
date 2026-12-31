package com.eignex.klause.solver.evidence

import com.eignex.klause.evidence.LinearSourceSemanticsChecker
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourcePremise
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceSemanticsChecker
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.exactForm
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.ir.rowsInto
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.finite.verifyOpenWitness
import com.eignex.klause.util.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

/** Exact explicit invocation pins in original coordinates; derived restrictions need separate justifications. */
fun Assumptions.sourceCondition(): SourceCondition {
    val integers = ints.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
        .mapValues { (_, value) -> BigFraction.ofLong(value) }
    return SourceCondition(bools, integers, integers)
}

/**
 * Assemble original-IR affine premises while retaining a complete source witness checker.
 * Returns null for sparse Boolean declarations, which have no explicit premise for each gap.
 */
fun Problem.sourceProofContext(
    scope: SourceScope,
    objective: LinearObjective? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SourceProofContext? {
    if (sourceLayout != null || scope.revision.semantics != "klause-ir-exact-v1" || cancellation()) return null
    val coordinates = buildSet {
        for (id in 0 until numBoolVars) add(SourceCoordinate(SourceCoordinate.Kind.Boolean, id))
        for (id in 0 until numIntVars) add(SourceCoordinate(SourceCoordinate.Kind.Integer, id))
        for (id in 0 until numRealVars) add(SourceCoordinate(SourceCoordinate.Kind.Real, id))
    }
    val premises = linkedMapOf<String, SourcePremise>()
    fun bound(id: String, coordinate: SourceCoordinate, value: BigFraction, upper: Boolean) {
        val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
        premises[id] = SourcePremise(SourceInequality(mapOf(coordinate to sign), value * sign))
    }
    for (id in 0 until numBoolVars) {
        if (cancellation()) return null
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Boolean, id)
        bound("bool/$id/lower", coordinate, BigFraction.ZERO, false)
        bound("bool/$id/upper", coordinate, BigFraction.ONE, true)
        premises["bool/$id/false"] = SourcePremise(
            SourceInequality(mapOf(coordinate to BigFraction.ONE), BigFraction.ZERO), mapOf(id to false),
        )
        premises["bool/$id/true"] = SourcePremise(
            SourceInequality(mapOf(coordinate to BigFraction.MINUS_ONE), BigFraction.MINUS_ONE), mapOf(id to true),
        )
    }
    for (id in 0 until numIntVars) {
        if (cancellation()) return null
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, id)
        if (intBounds.hasLower(id)) bound("int/$id/lower", coordinate, BigFraction.ofLong(intBounds.lower(id)), false)
        if (intBounds.hasUpper(id)) bound("int/$id/upper", coordinate, BigFraction.ofLong(intBounds.upper(id)), true)
    }
    for (id in 0 until numRealVars) {
        if (cancellation()) return null
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Real, id)
        BigFraction.ofDouble(realLower[id])?.let { bound("real/$id/lower", coordinate, it, false) }
        BigFraction.ofDouble(realUpper[id])?.let { bound("real/$id/upper", coordinate, it, true) }
    }
    for ((factorId, factor) in factors.withIndex()) {
        val impliedLit = if (factor is Linear && factor.isImplied) factor.activatorLit else Lit.NONE
        val fixedBoolVar = if (impliedLit != Lit.NONE) Lit.variable(impliedLit) else -1
        val fixedBoolVal = if (impliedLit != Lit.NONE) Lit.isPositive(impliedLit) else false
        val rows = if (factor is Linear && factor.isImplied) {
            checkNotNull(factor.guardedForm).rows
        } else factor.impliedLinearRows
        for ((rowId, row) in rows.withIndex()) {
            if (cancellation.stoppedAfter(row.size.toLong() + 1L)) return null
            val exactRow = row.exactForm(numRealVars)
            val activator = row.activator
            val cases = when {
                activator == LinearRow.ALWAYS -> listOf(
                    true to if (fixedBoolVar >= 0) mapOf(fixedBoolVar to fixedBoolVal) else emptyMap(),
                )
                activator == fixedBoolVar -> listOf(
                    fixedBoolVal to mapOf(fixedBoolVar to fixedBoolVal),
                )
                else -> listOf(
                    false to buildMap {
                        if (fixedBoolVar >= 0) put(fixedBoolVar, fixedBoolVal)
                        put(activator, false)
                    },
                    true to buildMap {
                        if (fixedBoolVar >= 0) put(fixedBoolVar, fixedBoolVal)
                        put(activator, true)
                    },
                )
            }
            for ((bits, entry) in cases.withIndex()) {
                if (cancellation()) return null
                val (truth, guards) = entry
                val form = exactRow.columnComparison(truth) { boolVar -> numRealVars + numIntVars + boolVar }
                if (form.op == LinearOp.NE) continue
                val exact = mutableListOf<ExactRationalInequality>()
                form.rowsInto(exact)
                for ((side, inequality) in exact.withIndex()) {
                    if (cancellation.stoppedAfter(inequality.columns.size.toLong() + 1L)) return null
                    val coefficients = inequality.columns.indices.associate { position ->
                        val column = inequality.columns[position]
                        val coordinate = when {
                            column < numRealVars -> SourceCoordinate(SourceCoordinate.Kind.Real, column)
                            column < numRealVars + numIntVars ->
                                SourceCoordinate(SourceCoordinate.Kind.Integer, column - numRealVars)
                            else -> SourceCoordinate(SourceCoordinate.Kind.Boolean, column - numRealVars - numIntVars)
                        }
                        coordinate to inequality.coefficients[position]
                    }
                    premises["factor/$factorId/row/$rowId/booleans/$bits/side/$side"] = SourcePremise(
                        SourceInequality(coefficients, inequality.rhs, inequality.strict), guards,
                    )
                }
            }
        }
    }
    if ((objective == null) != (scope.objective == null)) return null
    val coefficients = linkedMapOf<SourceCoordinate, BigFraction>()
    objective?.boolWeights?.forEachIndexed { id, value ->
        coefficients[SourceCoordinate(SourceCoordinate.Kind.Boolean, id)] = BigFraction.ofLong(value)
    }
    objective?.intCoefficients?.forEachIndexed { id, value ->
        coefficients[SourceCoordinate(SourceCoordinate.Kind.Integer, id)] = BigFraction.ofLong(value)
    }
    objective?.realCoefficients?.forEachIndexed { id, value ->
        coefficients[SourceCoordinate(SourceCoordinate.Kind.Real, id)] = BigFraction.ofDouble(value) ?: return null
    }
    if (coefficients.keys.any { it !in coordinates }) return null
    val restrictionChecker = LinearSourceSemanticsChecker(coordinates, premises.values.toList(), coefficients,
        BigFraction.ofLong(objective?.constant ?: 0L))
    val source = this
    val completeAffine = source.factors.all { factor ->
        if (factor !is Linear || !factor.isUnconditional || factor.boolLits.isNotEmpty() ||
            (!factor.isRange && factor.op == LinearOp.NE)
        ) return@all false
        true
    }
    val completeAbsSource = source.hasCompleteAbsSource()
    val checker = object : SourceSemanticsChecker {
        override fun witness(sample: Sample, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck {
            val pins = restrictionChecker.witness(sample, scope, cancellation)
            if (pins != SourceEvidenceCheck.Checked) return pins
            if (completeAffine || completeAbsSource) {
                if (completeAbsSource) {
                    val checked = source.checkAbsSourceWitness(sample, cancellation)
                    if (checked != SourceEvidenceCheck.Checked) return checked
                }
                return source.checkIntegerDomains(sample, cancellation)
            }
            if (source.factors.any {
                    it.variables.reals.isEmpty() &&
                        BuiltInPropagationProjectionProvider.select(it)?.assignmentCheck !=
                        AssignmentCheckCapability.EXACT
                }
            ) return SourceEvidenceCheck.Unavailable("original finite factor has no complete source witness checker")
            if (cancellation()) return SourceEvidenceCheck.Unavailable("original-source check cancelled")
            return when (val checked = verifyOpenWitness(source, sample, cancellation)) {
                is Verification.Accepted -> if (cancellation()) {
                    SourceEvidenceCheck.Unavailable("original-source check cancelled")
                } else SourceEvidenceCheck.Checked
                is Verification.Rejected -> SourceEvidenceCheck.Rejected(checked.reason)
                is Verification.Indeterminate -> SourceEvidenceCheck.Unavailable(checked.reason)
            }
        }

        override fun objectiveEquals(
            sample: Sample, value: SourceValue, scope: SourceScope, cancellation: ExecutionControl,
        ): SourceEvidenceCheck = restrictionChecker.objectiveEquals(sample, value, scope, cancellation)

        override fun ray(claim: SourceClaim.Ray, scope: SourceScope,
            cancellation: ExecutionControl): SourceEvidenceCheck {
            if (!completeAffine) {
                return SourceEvidenceCheck.Unavailable("original source recession derivation unavailable")
            }
            val point = witness(claim.sample, scope, cancellation)
            if (point != SourceEvidenceCheck.Checked) return point
            return restrictionChecker.ray(claim, scope, cancellation)
        }
    }
    return SourceProofContext(scope, coordinates, premises, coefficients,
        BigFraction.ofLong(objective?.constant ?: 0L), checker, semantics)
}

// Each integer's declared set, whose holes the affine premises leave out.
internal fun Problem.checkIntegerDomains(sample: Sample, cancellation: ExecutionControl): SourceEvidenceCheck {
    for (id in 0 until numIntVars) {
        if (cancellation()) return SourceEvidenceCheck.Unavailable("original-source check cancelled")
        val domain = intDomainOrNull(id) ?: continue
        val value = sample.exactIntValue(id)
        if (!value.fitsLong() || value.toLongExact() !in domain) {
            return SourceEvidenceCheck.Rejected("original integer value is outside its declared set")
        }
    }
    return SourceEvidenceCheck.Checked
}
