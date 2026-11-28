package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.hasDeclaredBinarySides
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class LinearAuthorityPrefixRefutation(
    private val query: LinearAuthorityQuery,
    private val budget: SourceLpBudget,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = requireNotNull(budget.funding)
    private val startWork = funding.spent
    private val startAllocation = funding.allocated
    private val startTime = Monotonic.markNow()
    private val stop = cancellation or ExecutionControl {
        funding.paused || funding.spent - startWork >= 5_000_000L ||
            funding.allocated - startAllocation >= 16L * 1024L * 1024L
    }
    private val source = query.context
    private val indices = query.coordinates.withIndex().associate { it.value to it.index }
    private val originals = query.cited.indices.filter {
        it !in query.inactive && query.cited[it].second is SourceDerivation.Premise
    }
    private val base = originals.map { query.closureRows[it] }
    private val attempted = HashSet<Pair<SourceInequality, SourceCondition>>()

    fun find(cuts: Sequence<LinearAuthorityCut>): SourceEvidence? {
        budget.observe(preparation = 1L + query.cited.size + query.coordinates.size)
        funding.charge(0L, 256L + 112L * (query.cited.size + query.coordinates.size))
        try {
            for (cut in cuts.take(6)) {
                if (stop()) break
                probe(cut)?.let { return it }
            }
            return null
        } finally {
            observe("Work", funding.spent - startWork)
            observe("Allocation", funding.allocated - startAllocation)
            observe("Nanos", startTime.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("Stopped", 1L)
        }
    }

    private fun probe(cut: LinearAuthorityCut): SourceEvidence? {
        val activity = cut.inequality.coefficients
        budget.observe(preparation = 1L + 12L * activity.size)
        funding.charge(0L, 256L + 128L * activity.size)
        val prefix = activity.entries.asSequence().filter { (coordinate, _) ->
            coordinate.kind == SourceCoordinate.Kind.Integer && source.hasDeclaredBinarySides(coordinate)
        }.sortedWith { left, right ->
            val leftMagnitude = if (left.value < BigFraction.ZERO) left.value.negated() else left.value
            val rightMagnitude = if (right.value < BigFraction.ZERO) right.value.negated() else right.value
            val order = rightMagnitude.compareTo(leftMagnitude)
            if (order == 0) left.key.id.compareTo(right.key.id) else order
        }.take(4).toList()
        if (prefix.isEmpty()) {
            observe("NoBinaryPrefix", 1L)
            return null
        }
        val ranked = prefix.map { (coordinate, coefficient) ->
            SourceDerivation.Assumption(coordinate, upper = coefficient < BigFraction.ZERO)
        }
        val costs = query.coordinates.map { activity[it] ?: BigFraction.ZERO }
        for (size in ranked.size downTo 1) {
            val restrictions = ranked.take(size)
            val condition = restrictions.fold(SourceCondition()) { scope, side -> scope.withPrefixSide(side) }
            if (stop() || !attempted.add(cut.inequality to condition)) return null
            if (size != ranked.size) observe("PrefixBackoffs", 1L)
            observe("Queries", 1L)
            observe("PrefixLiterals", restrictions.size.toLong())
            budget.observe(preparation = 1L + base.size + size)
            funding.charge(0L, 256L + 8L * base.size + 128L * size)
            val rows = base + restrictions.map { side ->
                val sign = if (side.upper) BigFraction.ONE else BigFraction.MINUS_ONE
                SourceInequality(mapOf(side.coordinate to sign),
                    if (side.upper) BigFraction.ZERO else BigFraction.MINUS_ONE).row(indices)
            }
            val scope = source.scope.copy(condition = condition)
            val lp = LinearAuthorityLp(budget, guidancePolicy = SparseSourceLpPolicy(quantum = 600_000L))
            val guide = try {
                lp.advance(rows, costs, BigFraction.ZERO, scope, stop, emptySet(), unconditionalRows = true)
            } finally {
                budget.closeOwner(lp)
            }
            if (guide == null) {
                observe("QueryUnavailable", 1L)
                return null
            }
            guide.termination?.let { observe("Termination${it.name}", 1L) }
            if (guide.paused) {
                observe("QueryPaused", 1L)
                return null
            }
            if (guide.coordinateConflictWeights != null || guide.result.result.verdict == LpVerdict.INFEASIBLE) {
                observe("BaseConflict", 1L)
                continue
            }
            return refute(cut, restrictions, guide.result)
        }
        return null
    }

    private fun refute(cut: LinearAuthorityCut, restrictions: List<SourceDerivation.Assumption>,
        result: LinearAuthorityLpResult): SourceEvidence? {
        val bound = result.result.bound?.value
        val weights = result.boundWeights
        if (bound == null || weights == null || weights.size != base.size + restrictions.size) {
            observe("NoCheckedLowerBound", 1L)
            return null
        }
        if (bound < cut.inequality.rhs || (bound == cut.inequality.rhs && !cut.inequality.strict)) {
            observe("NonseparatingLowerBound", 1L)
            return null
        }
        val cutEvidence = SourceEvidence(source.scope, SourceClaim.Consequence(cut.inequality), cut.derivation)
        val terms = arrayListOf(SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Import(cutEvidence)))
        var used = SourceCondition()
        for ((index, weight) in weights.withIndex()) {
            if (stop()) return null
            if (weight.isZero) continue
            val proof = if (index < originals.size) query.cited[originals[index]].second else {
                restrictions[index - originals.size].also { used = used.withPrefixSide(it) }
            }
            terms += SourceDerivation.Combination.Term(weight, proof)
        }
        if (used == SourceCondition()) {
            observe("NoPrefixMultiplier", 1L)
            return null
        }
        val evidence = SourceEvidence(source.scope.copy(condition = used), SourceClaim.Refutation,
            SourceDerivation.Combination(terms))
        val checking = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            funding.charge(0L, 64L)
            false
        }
        if (SourceEvidenceVerifier(source.atScope(evidence.scope)).verify(evidence, checking) !=
            SourceEvidenceCheck.Checked || stop()) {
            observe("ProofDeclined", 1L)
            return null
        }
        observe("SelectedCutRefutations", 1L)
        return evidence
    }

    private fun SourceCondition.withPrefixSide(side: SourceDerivation.Assumption): SourceCondition =
        bound(side.coordinate, if (side.upper) BigFraction.ZERO else BigFraction.ONE, side.upper)
}
