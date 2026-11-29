package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.evidence.SourceBoundImport
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedLifecycle
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class LinearProofLearning(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val observe: (String) -> Unit,
) {
    internal class Restriction(
        val coordinate: SourceCoordinate, val endpoint: BigFraction, val upper: Boolean,
    ) {
        fun holds(condition: SourceCondition): Boolean {
            val value = condition.boundValue(coordinate, upper) ?: return false
            return if (upper) value <= endpoint else value >= endpoint
        }

        fun canSplit(condition: SourceCondition): Boolean {
            if (coordinate.kind != SourceCoordinate.Kind.Integer || endpoint.den != BIG_ONE) return false
            val opposite = condition.boundValue(coordinate, !upper) ?: return true
            return if (upper) opposite <= endpoint else opposite >= endpoint
        }
    }

    internal class Match internal constructor(
        internal val entry: Entry, val evidence: SourceEvidence, val missing: Restriction?,
    )

    internal class Entry(
        val proof: SourceEvidence, val kind: LearnedKind, val value: BigFraction?,
        val restrictions: List<Restriction>,
    )

    private val entries = ArrayDeque<Entry>()
    private val lifecycle = LearnedLifecycle()
    private val checker by lazy { source.withLinearAuthority() }
    private val minimizes = source.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var spent = 0L
    private var checkedShape: Long? = null
    private var shapeDeclined = false

    fun observations(): Map<String, Long> = lifecycle.snapshot() +
        mapOf("numericalProofLearningWork" to spent)

    fun retain(evidence: SourceEvidence) {
        val claim = evidence.claim
        val kind = when (claim) {
            SourceClaim.Refutation -> LearnedKind.SourceRefutation
            is SourceClaim.Bound -> LearnedKind.SourceCutoff
            else -> return
        }
        if (evidence.scope.condition.coordinateRestrictionCount <= source.scope.condition.coordinateRestrictionCount ||
            !pay(1L)) return
        lifecycle.note(kind, LearnedStage.Constructed)
        val proof = reduceLinearProofScope(source, evidence) { pay(it) } ?: return
        val condition = proof.scope.condition
        val restrictionCount = condition.coordinateRestrictionCount
        if (restrictionCount > 40L || !pay(restrictionCount + 1L)) return
        if (!pay(entries.size * (1L + restrictionCount)) ||
            entries.any { it.proof.scope == proof.scope && it.proof.claim == proof.claim }) return
        val shape = verifierShape() ?: return
        if (!pay(shape, 32L * shape + 64L * restrictionCount)) return
        val maxPolls = minOf(4_096L, funding.availableWork / 8L)
        var polls = 0L
        val checked = SourceEvidenceVerifier(checker.atScope(proof.scope), maximumSteps = 4_096).verify(proof,
            ExecutionControl { ++polls > maxPolls || !pay(1L) })
        if (checked != SourceEvidenceCheck.Checked || stop()) return
        val restrictions = condition.lower.map { (coordinate, endpoint) ->
            Restriction(coordinate, endpoint, false)
        } + condition.upper.map { (coordinate, endpoint) -> Restriction(coordinate, endpoint, true) }
        if (entries.size == MAX_ENTRIES) evict()
        entries.addLast(Entry(proof, kind, ((claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value,
            restrictions))
        lifecycle.note(kind, LearnedStage.Admitted)
    }

    fun find(condition: SourceCondition, incumbent: () -> BigFraction?): Match? {
        if (entries.isEmpty() || !pay(1L + source.scope.condition.coordinateRestrictionCount) ||
            !condition.implies(source.scope.condition)) return null
        val bools = condition.bools
        val integerRows = condition.integerRows
        var unit: Pair<Entry, Restriction>? = null
        for (entry in entries.asReversed()) {
            val required = entry.proof.scope.condition
            if (!pay(1L + required.coordinateRestrictionCount + required.integerRowStorageEntries)) return null
            if (!required.bools.all { (id, pinned) -> bools[id] == pinned } ||
                !integerRows.containsAll(required.integerRows)) continue
            var missing: Restriction? = null
            var applicable = true
            for (side in entry.restrictions) {
                if (side.holds(condition)) continue
                if (missing != null || !side.canSplit(condition)) {
                    applicable = false
                    break
                }
                missing = side
            }
            if (!applicable) continue
            if (entry.kind == LearnedKind.SourceCutoff) {
                val standing = incumbent() ?: continue
                val value = checkNotNull(entry.value)
                if (if (minimizes) value < standing else value > standing) continue
            }
            if (missing == null) return match(condition, entry, null)
            if (unit == null) unit = entry to missing
        }
        return unit?.let { (entry, missing) -> match(condition, entry, missing) }
    }

    private fun match(condition: SourceCondition, entry: Entry, missing: Restriction?): Match? {
        if (!pay(1L, 192L + 64L * condition.coordinateRestrictionCount)) return null
        val proved = missing?.let { condition.bound(it.coordinate, it.endpoint, it.upper) } ?: condition
        val derivation = if (entry.kind == LearnedKind.SourceCutoff) SourceBoundImport(entry.proof)
        else SourceDerivation.Import(entry.proof)
        val evidence = SourceEvidence(source.scope.copy(condition = proved), entry.proof.claim, derivation)
        lifecycle.note(entry.kind, LearnedStage.Asserted)
        return Match(entry, evidence, missing)
    }

    fun consumed(match: Match) {
        lifecycle.note(match.entry.kind, LearnedStage.Consumed)
        val scope = if (match.entry.kind == LearnedKind.SourceCutoff) "Cutoff" else "Infeasible"
        val use = if (match.missing == null) "Closure" else "UnitSplit"
        observe("numericalProofLearning$scope$use")
    }

    private fun verifierShape(): Long? {
        if (shapeDeclined) return null
        checkedShape?.let { return it }
        var size = 1L + source.coordinateCount + source.premiseCount
        if (size > 2_048L || !pay(size)) {
            shapeDeclined = size > 2_048L
            return null
        }
        val admitted = source.allPremises { _, premise ->
            val terms = premise.inequality.supportSize.toLong() + premise.guardCount + premise.integerPinCount
            size += terms
            size <= 2_048L && pay(terms + 1L)
        }
        if (!admitted) {
            shapeDeclined = size > 2_048L
            return null
        }
        return size.also { checkedShape = size }
    }

    private fun pay(work: Long, bytes: Long = 0L): Boolean =
        if (stop() || work >= funding.availableWork / 8L || work > MAX_WORK - spent ||
            bytes > funding.remainingAllocation / 8L) false else {
            budget.observe(conflictCertification = work)
            funding.charge(0L, bytes)
            spent += work
            true
        }

    private fun evict() {
        lifecycle.note(entries.removeFirst().kind, LearnedStage.Retired)
    }

    fun clear() {
        while (entries.isNotEmpty()) evict()
    }

    private companion object {
        const val MAX_ENTRIES = 32
        const val MAX_WORK = 160_000L
    }
}
