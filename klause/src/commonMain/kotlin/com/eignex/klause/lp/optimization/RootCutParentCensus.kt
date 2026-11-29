package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.time.TimeSource.Monotonic

internal class RootCutParentCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    private val cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(200_000_000L, 256L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 24, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val checkedParents = mutableSetOf<SourceCondition>()
    private val originalProofs = ArrayList<SourceDerivation>()
    private val context get() = query.context
    private fun count(stage: String) = observe(stage, 1L)

    fun inspect() {
        funding.grant(Long.MAX_VALUE)
        val started = Monotonic.markNow()
        try {
            inspectFunded()
        } finally {
            observe("Work", funding.spent)
            observe("ModeledAllocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) count("Stopped")
        }
    }

    private fun inspectFunded() {
        if (context.coordinates.size != query.coordinates.size ||
            context.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) {
            count("Unsupported")
            return
        }
        val definitions = template.cuts?.rows ?: return
        val ids = definitions.indices.filter { id ->
            val family = definitions[id].family
            family == CutFamily.SOURCE_AGGREGATION || family == CutFamily.AGGREGATION_MIR
        }
        observe("CheckedUninstalled", ids.count { it in query.checkedCuts && it !in query.installedCuts }.toLong())
        val installed = ids.filter { it in query.installedCuts && it in query.checkedCuts }
        observe("Installed", installed.size.toLong())
        if (installed.isEmpty()) return

        val projection = RootCutCoverProjection(query, stop,
            { work, bytes ->
                budget.observe(preparation = work)
                funding.charge(0L, bytes)
            }, { stage, amount ->
                if (stage.startsWith("DenseFiniteProjectionMissing") || stage == "DenseFiniteProjectionNoCover") {
                    observe(stage.removePrefix("DenseFiniteProjection"), amount)
                }
            })
        val originals = ArrayList<ExactRationalInequality>()
        for (id in query.cited.indices) {
            if (stop()) return
            if (id !in query.inactive && query.cited[id].second is SourceDerivation.Premise) {
                originals += query.rows[id]
                originalProofs += query.cited[id].second
            }
        }
        if (originals.size != context.premiseCount) {
            count("IncompleteParent")
            return
        }
        for (id in installed) {
            if (stop() || checkedParents.size >= MAX_PARENTS) break
            val cut = definitions[id]
            val evidence = SourceEvidence(context.scope, SourceClaim.Consequence(cut.inequality), cut.derivation)
            val projected = if (cut.mixed) projection.project(cut, evidence) ?: continue else evidence
            val projectedRow = (projected.claim as SourceClaim.Consequence).inequality
            val exactDerivation = if (cut.mixed) {
                // A binary box has integral minimum activity in the scaled row. A cover
                // of the rounded side also contradicts the unrounded selected-cut projection.
                (projected.derivation as SourceDerivation.IntegerRounding).inequality
            } else SourceDerivation.Import(evidence)
            if (projectedRow.supportSize !in 1..8 ||
                projectedRow.coefficients.keys.any { !isBinary(it) }) {
                count("UnsupportedProjection")
                continue
            }
            inspectCovers(id, cut, projectedRow, exactDerivation, originals)
        }
    }

    private fun inspectCovers(
        id: Int,
        cut: LinearAuthorityCut,
        row: SourceInequality,
        proof: SourceDerivation,
        originals: List<ExactRationalInequality>,
    ) {
        val entries = row.coefficients.entries.toList()
        val adverse = entries.map { it.value > BigFraction.ZERO }
        val weights = entries.map { (_, coefficient) ->
            if (coefficient < BigFraction.ZERO) coefficient.negated() else coefficient
        }
        val minimum = entries.fold(BigFraction.ZERO) { value, entry ->
            if (entry.value < BigFraction.ZERO) value + entry.value else value
        }
        fun conflicts(value: BigFraction) = value > row.rhs || (row.strict && value == row.rhs)
        for (mask in 1 until (1 shl entries.size)) {
            if (stop() || checkedParents.size >= MAX_PARENTS) return
            budget.observe(preparation = 1L + entries.size)
            val fixed = entries.indices.filter { mask and (1 shl it) != 0 }
            val activity = fixed.fold(minimum) { value, column -> value + weights[column] }
            if (!conflicts(activity) || fixed.any { conflicts(activity - weights[it]) }) continue
            count("Covers")
            var condition = SourceCondition()
            val terms = arrayListOf(SourceDerivation.Combination.Term(BigFraction.ONE, proof))
            val restrictions = ArrayList<ExactRationalInequality>()
            val restrictionProofs = ArrayList<SourceDerivation>()
            for ((column, entry) in entries.withIndex()) {
                val coordinate = entry.key
                val upper = !adverse[column]
                val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
                if (column in fixed) {
                    val bound = if (upper) BigFraction.ZERO else BigFraction.ONE
                    condition = condition.bound(coordinate, bound, upper)
                    restrictions += SourceInequality(mapOf(coordinate to sign), bound * sign).row(template.indices)
                }
                val justification = if (column in fixed) SourceDerivation.Assumption(coordinate, upper)
                else SourceDerivation.Premise("int/${coordinate.id}/${if (upper) "upper" else "lower"}")
                if (column in fixed) restrictionProofs += justification
                terms += SourceDerivation.Combination.Term(weights[column], justification)
            }
            val scope = context.scope.copy(condition = condition)
            val evidence = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
            val checking = stop or ExecutionControl {
                budget.observe(conflictCertification = 1L)
                funding.charge(0L, 64L)
                false
            }
            if (SourceEvidenceVerifier(context.atScope(scope)).verify(evidence, checking) !=
                SourceEvidenceCheck.Checked || stop()) {
                count("Unverified")
                continue
            }
            count("CheckedWithInstalledSupport")
            if (!checkedParents.add(condition)) {
                count("DuplicateCondition")
                continue
            }
            val index = checkedParents.size - 1
            observe("Sample${index}CutId", id.toLong())
            for (column in fixed) {
                val side = if (adverse[column]) "Lower" else "Upper"
                observe("Sample${index}${side}Int${entries[column].key.id}", 1L)
            }
            val parent = originals + restrictions
            val guide = parentGuidance(parent, condition)
            val weights = guide?.coordinateConflictWeights ?: guide?.result?.conflictWeights
            if (weights != null) {
                val parentDerivation = originalProofs + restrictionProofs
                if (checkParentConflict(condition, weights, parentDerivation)) {
                    count("ParentCheckedRefutation")
                    observe("Sample${index}ParentCheckedRefutation", 1L)
                    continue
                }
                count("ParentConflictProofDeclined")
            }
            val cutRow = cut.inequality.row(template.indices)
            val point = exactParent(parent, cutRow, guide?.point)
            if (point == null) {
                count("ParentPointUnavailable")
                continue
            }
            if (point.satisfiesSourceRows(listOf(cutRow), stop) || stop()) {
                count("PointDoesNotSeparate")
                continue
            }
            count("NovelRefutation")
            val pins = fixed.joinToString(",") { "${entries[it].key.id}=${if (adverse[it]) 1 else 0}" }
            println("FINITE_CUT_PARENT sample=$index cut=$id family=${cut.family} pins=$pins " +
                "point=${query.coordinates.indices.joinToString(",") { "${query.coordinates[it]}=${point[it]}" }}")
        }
    }

    private fun isBinary(coordinate: SourceCoordinate): Boolean {
        if (coordinate.kind != SourceCoordinate.Kind.Integer) return false
        for (upper in listOf(false, true)) {
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            val side = context.premise("int/${coordinate.id}/${if (upper) "upper" else "lower"}")?.inequality
                ?: return false
            if (side.strict || side.supportSize != 1 || side.coefficient(coordinate) != sign ||
                side.rhs != if (upper) BigFraction.ONE else BigFraction.ZERO) return false
        }
        return true
    }

    private fun parentGuidance(
        rows: List<ExactRationalInequality>,
        condition: SourceCondition,
    ): LinearAuthorityLpGuidance? {
        budget.observe(preparation = 1L + rows.size + query.coordinates.size)
        funding.charge(0L, 256L + 8L * (rows.size + query.coordinates.size))
        val costs = List(query.coordinates.size) { BigFraction.ZERO }
        val scope = context.scope.copy(condition = condition)
        val allowance = SparseSourceLpPolicy(quantum = 1_000_000L,
            certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
                maxWork = 2_000_000L, maxAllocation = 64L * 1024 * 1024, maxAttempts = 1))
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = allowance)
        try {
            repeat(12) {
                if (stop()) return null
                val candidate = owner.advance(rows, costs, BigFraction.ZERO, scope, stop,
                    emptySet(), unconditionalRows = true) ?: return null
                if (!candidate.paused) {
                    candidate.termination?.let { count("ParentTermination${it.name}") }
                    return candidate
                }
            }
            count("ParentGuideQuantumLimit")
            return null
        } finally {
            budget.closeOwner(owner)
        }
    }

    private fun checkParentConflict(
        condition: SourceCondition,
        weights: List<BigFraction>,
        derivations: List<SourceDerivation>,
    ): Boolean {
        if (weights.size != derivations.size || weights.any { it < BigFraction.ZERO }) return false
        val scope = context.scope.copy(condition = condition)
        val terms = weights.mapIndexedNotNull { index, weight ->
            if (weight.isZero) null else SourceDerivation.Combination.Term(weight, derivations[index])
        }
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
        val checking = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            funding.charge(0L, 64L)
            false
        }
        return SourceEvidenceVerifier(context.atScope(scope)).verify(evidence, checking) ==
            SourceEvidenceCheck.Checked && !stop()
    }

    private fun exactParent(
        rows: List<ExactRationalInequality>,
        cut: ExactRationalInequality,
        candidate: List<BigFraction>?,
    ): List<BigFraction>? {
        val work = rows.sumOf { 1L + it.columns.size }
        budget.observe(preparation = work)
        funding.charge(0L, 64L * rows.size + 16L * work)
        if (stop()) return null
        if (candidate?.size == query.coordinates.size) {
            val reconstructed = candidate.map { value ->
                if (stop()) return null
                val rational = reconstructRational(value.toDouble(), onStep = { budget.observe(refinement = 1L) })
                rational?.let { BigFraction.of(bigIntOf(it.numerator), bigIntOf(it.denominator)) } ?: value
            }
            budget.observe(refinement = work * 2L)
            for (point in listOf(reconstructed, candidate)) {
                if (!stop() && point.satisfiesSourceRows(rows, stop) &&
                    !point.satisfiesSourceRows(listOf(cut), stop) && !stop()) return point
            }
        }
        val violation = ExactRationalInequality(cut.columns, cut.coefficients.map { it.negated() },
            cut.rhs.negated(), strict = !cut.strict)
        val point = sourceLpPoint(rows + violation, query.coordinates.size, budget, stop) ?: return null
        budget.observe(refinement = work)
        return point.takeIf { !stop() && it.satisfiesSourceRows(rows, stop) && !stop() }
    }

    private companion object {
        const val MAX_PARENTS = 8
    }
}
