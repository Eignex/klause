package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.optimization.LinearAuthorityCut
import com.eignex.klause.lp.optimization.LinearAuthorityLp
import com.eignex.klause.lp.optimization.LinearAuthorityQuery
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.row
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.toLongExact
import kotlin.time.TimeSource.Monotonic

internal class ObservedPrefixCensus(
    private val query: LinearAuthorityQuery,
    private val selected: List<LinearAuthorityCut>,
    private val budget: SourceLpBudget,
) {
    private val funding = requireNotNull(budget.funding)
    private val allowance = SparseSourceLpPolicy(floating = LpFloatAllowance(600_000L, 256),
        quantum = 600_000L, certificate = ReconstructionLimits(maxWork = 320_000L, maxAllocation = 2_000_000L))
    private var next = 0
    private var work = 0L
    private var allocation = 0L
    private val counts = mutableMapOf("Selected" to selected.size.toLong())
    val observations: Map<String, Long> get() = counts.mapKeys { "numericalObservedPrefix${it.key}" }

    fun inspect(prefixes: OrdinaryFinitePrefixes, cancellation: ExecutionControl) {
        val startWork = funding.spent
        val startAllocation = funding.allocated
        val started = Monotonic.markNow()
        val stop = cancellation or ExecutionControl {
            funding.paused || work + funding.spent - startWork >= 5_000_000L ||
                allocation + funding.allocated - startAllocation >= 16L * 1024L * 1024L
        }
        if (next >= prefixes.size || stop()) return
        val lp = LinearAuthorityLp(budget, guidancePolicy = allowance, retain = true,
            onCutMetric = { stage, amount ->
                if (stage.startsWith("PointCertificate") || stage == "OwnerReused" || stage == "OwnerPrepared") {
                    count(stage, amount)
                }
            })
        try {
            while (!stop()) {
                val prefix = prefixes.sample(next) ?: break
                for ((kind, sides) in listOf("Lower" to prefix.lower, "Upper" to prefix.upper)) {
                    for ((coordinate, value) in sides) {
                        counts["Sample${next}${kind}Int${coordinate.id}"] = value.num.toLongExact()
                    }
                }
                val sampleIndex = next++
                count("Queries")
                val outcome = probe(prefix, stop, lp)
                count(outcome)
                count("Sample${sampleIndex}Outcome$outcome")
            }
        } finally {
            budget.closeOwner(lp)
            val spent = funding.spent - startWork
            val allocated = funding.allocated - startAllocation
            work += spent
            allocation += allocated
            count("Work", spent)
            count("Allocation", allocated)
            count("Nanos", started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun probe(prefix: SourceCondition, stop: ExecutionControl, lp: LinearAuthorityLp): String {
        if (!query.unconditionalRows) return "GuardedParent"
        val source = query.context
        val indices = query.coordinates.withIndex().associate { it.value to it.index }
        val originals = query.cited.indices.filter {
            it !in query.inactive && query.cited[it].second is SourceDerivation.Premise
        }
        val rows = originals.mapTo(ArrayList()) { query.rows[it] }
        val derivations = originals.mapTo(ArrayList()) { query.cited[it].second }
        for ((upper, sides) in listOf(false to prefix.lower, true to prefix.upper)) {
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            for ((coordinate, value) in sides) {
                if (coordinate !in indices) return "UnavailableCoordinate"
                rows += SourceInequality(mapOf(coordinate to sign), value * sign).row(indices)
                derivations += SourceDerivation.Assumption(coordinate, upper)
            }
        }
        val parentSize = rows.size
        for (cut in selected) {
            rows += cut.inequality.row(indices)
            derivations += SourceDerivation.Import(
                SourceEvidence(source.scope, SourceClaim.Consequence(cut.inequality), cut.derivation))
        }
        val setup = 1L + 4L * query.cited.size + 4L * query.coordinates.size
        funding.charge(0L, 256L + 128L * (rows.size + query.coordinates.size))
        budget.observe(preparation = setup)
        if (stop()) return "Stopped"

        val scope = source.scope.copy(condition = prefix)
        val guide = lp.advance(rows, List(indices.size) { BigFraction.ZERO }, BigFraction.ZERO, scope, stop,
            emptySet(), unconditionalRows = true, certifyPoint = true)
        if (guide == null) count("NoGuidance")
        guide?.phase?.let { count("Phase${it.name}") }
        if (guide?.paused == true) count("QueryPaused")
        guide?.termination?.let { count("Termination${it.name}") }
        val conflict = guide?.coordinateConflictWeights ?: guide?.result?.conflictWeights
        if (conflict?.size == rows.size) {
            val terms = conflict.mapIndexedNotNull { index, weight ->
                if (weight.isZero) null else SourceDerivation.Combination.Term(weight, derivations[index])
            }
            val evidence = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
            val checking = stop or ExecutionControl {
                funding.charge(0L, 64L)
                budget.observe(conflictCertification = 1L)
                false
            }
            if (SourceEvidenceVerifier(source.atScope(scope)).verify(evidence, checking) !=
                SourceEvidenceCheck.Checked || stop()) {
                return "ConflictUnverified"
            }
            val participants = (parentSize until rows.size).count { conflict[it].signum() > 0 }
            if (participants == 0) return "ParentConflict"
            count("CheckedSelectedConflict")
            count("SelectedMultipliers", participants.toLong())
            return if (sourceLpPoint(rows.subList(0, parentSize), indices.size, budget, stop, allowance) != null)
                "NovelRefutation" else "ParentPointUnavailable"
        }
        val candidate = guide?.exactPoint ?: guide?.point
        if (candidate != null) {
            val work = indices.size.toLong() + rows.sumOf { it.columns.size.toLong() + 1L }
            budget.observe(refinement = work)
            if (!stop() && candidate.satisfiesSourceRows(rows, stop)) return "SelectedFeasible"
        }
        return "Unresolved"
    }

    private fun count(key: String, count: Long = 1L) {
        counts[key] = (counts[key] ?: 0L) + count
    }
}
