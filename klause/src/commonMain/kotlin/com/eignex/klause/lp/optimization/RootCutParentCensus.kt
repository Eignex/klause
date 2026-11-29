package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.CutFamily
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
            val point = exactParent(parent)
            if (point == null) {
                count("ParentPointUnavailable")
                continue
            }
            if (point.satisfiesSourceRows(listOf(cut.inequality.row(template.indices)), stop) || stop()) {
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

    private fun exactParent(rows: List<ExactRationalInequality>): List<BigFraction>? {
        val work = rows.sumOf { 1L + it.columns.size }
        budget.observe(preparation = work)
        funding.charge(0L, 64L * rows.size + 16L * work)
        if (stop()) return null
        val interior = rows.map {
            if (it.columns.size <= 1 || it.strict) it
            else ExactRationalInequality(it.columns, it.coefficients, it.rhs, strict = true)
        }
        val point = sourceLpPoint(interior, query.coordinates.size, budget, stop)
            ?: sourceLpPoint(rows, query.coordinates.size, budget, stop)
            ?: return null
        budget.observe(refinement = work)
        return point.takeIf { !stop() && it.satisfiesSourceRows(rows, stop) && !stop() }
    }

    private companion object {
        const val MAX_PARENTS = 8
    }
}
