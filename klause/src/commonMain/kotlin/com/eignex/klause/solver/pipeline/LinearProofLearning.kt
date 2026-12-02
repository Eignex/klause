package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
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
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class LinearProofLearning(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val wholeRegionsOnly: Boolean = false,
    private val twoBoundsOnly: Boolean = false,
    private val observe: (String) -> Unit,
) {
    internal sealed interface Offer

    internal class Match internal constructor(
        internal val kind: LearnedKind, val evidence: SourceEvidence, val missing: Restriction?,
    ) : Offer

    internal class DeferredUnit internal constructor(val restriction: Restriction, val check: () -> Match?) : Offer

    internal sealed interface RegionFit

    private data object WholeRegion : RegionFit

    internal class Restriction(
        val coordinate: SourceCoordinate, val endpoint: BigFraction, val upper: Boolean,
    ) : RegionFit {
        val splitThreshold: BigFraction get() = if (upper) endpoint else endpoint - BigFraction.ONE
    }

    private class TwoRequiredBounds(private val first: Restriction, private val second: Restriction) {
        fun holds(condition: SourceCondition): Boolean = holds(condition, first) && holds(condition, second)

        fun canReach(condition: SourceCondition): Boolean =
            if (holds(condition, first)) compatible(condition, second)
            else holds(condition, second) && compatible(condition, first)

        private fun compatible(condition: SourceCondition, bound: Restriction): Boolean {
            val opposite = condition.boundValue(bound.coordinate, !bound.upper) ?: return true
            return if (bound.upper) opposite <= bound.endpoint else opposite >= bound.endpoint
        }

        private fun holds(condition: SourceCondition, bound: Restriction): Boolean {
            val current = condition.boundValue(bound.coordinate, bound.upper) ?: return false
            return if (bound.upper) current <= bound.endpoint else current >= bound.endpoint
        }
    }

    private class Entry(
        val proof: SourceEvidence, val kind: LearnedKind, val value: BigFraction?,
        val anchors: LongArray,
        val requiredBounds: TwoRequiredBounds?,
        var unchecked: ReducedLinearProof?,
    ) {
        var rejected = false
        var retired = false
        var unitOffered = false
        var visited = 0L
        val checked: Boolean get() = unchecked == null && !rejected
    }

    private class RetentionMetrics {
        var work = 0L
        var reductionWork = 0L
        var declinedReductions = 0L
        var duplicateEntries = 0L
        var indexedEntries = 0L
        var scopeWork = 0L
        var cachedMatches = 0L

        fun counts(kind: String): Map<String, Long> {
            val prefix = "numericalProofLearning" + kind
            return mapOf(
                (prefix + "RetentionWork") to work,
                (prefix + "ReductionWork") to reductionWork,
                (prefix + "DeclinedReductions") to declinedReductions,
                (prefix + "DuplicateEntries") to duplicateEntries,
                (prefix + "IndexedEntries") to indexedEntries,
                (prefix + "ScopeWork") to scopeWork,
                (prefix + "CachedMatches") to cachedMatches,
            )
        }
    }

    private val entries = ArrayDeque<Entry>()
    private val indexed = MutableLongObjectMap<MutableList<Entry>>()
    private val lifecycle = LearnedLifecycle()
    private val minimizes = source.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var spent = 0L
    private var matchWork = 0L
    private var lookup = 0L
    private val cutoffRetention = RetentionMetrics()
    private val infeasibilityRetention = RetentionMetrics()

    fun observations(): Map<String, Long> = lifecycle.snapshot() +
        mapOf("numericalProofLearningWork" to spent, "numericalProofLearningMatchWork" to matchWork) +
        cutoffRetention.counts("Cutoff") + infeasibilityRetention.counts("Infeasibility")

    fun retain(
        evidence: SourceEvidence,
        hasReceiver: ((visit: () -> Boolean, covers: (SourceCondition) -> Boolean) -> Boolean)? = null,
    ) {
        val claim = evidence.claim
        val kind = when (claim) {
            SourceClaim.Refutation -> LearnedKind.SourceRefutation
            is SourceClaim.Bound -> LearnedKind.SourceCutoff
            else -> return
        }
        val metrics = if (kind == LearnedKind.SourceCutoff) cutoffRetention else infeasibilityRetention
        val before = spent
        try {
            retain(evidence, kind, metrics, hasReceiver)
        } finally {
            metrics.work += spent - before
        }
    }

    private fun retain(
        evidence: SourceEvidence, kind: LearnedKind, metrics: RetentionMetrics,
        hasReceiver: ((visit: () -> Boolean, covers: (SourceCondition) -> Boolean) -> Boolean)?,
    ) {
        if (evidence.scope.condition.coordinateRestrictionCount <= source.scope.condition.coordinateRestrictionCount ||
            !pay(1L)) return
        lifecycle.note(kind, LearnedStage.Constructed)
        val before = spent
        val reduced = reduceLinearProofScope(source, evidence, ::pay)
        metrics.reductionWork += spent - before
        if (reduced == null) {
            metrics.declinedReductions++
            return
        }
        val proof = reduced.evidence
        val condition = proof.scope.condition
        val restrictionCount = condition.coordinateRestrictionCount
        if (restrictionCount > 40L || !pay(restrictionCount + 1L, 384L + 64L * restrictionCount)) return
        val requiredBounds = if (wholeRegionsOnly && kind == LearnedKind.SourceRefutation) {
            twoRequiredBounds(condition)
        } else null
        if (twoBoundsOnly && kind == LearnedKind.SourceRefutation && requiredBounds == null) {
            observe("numericalProofLearningTwoBoundDeclines")
            return
        }
        if (requiredBounds != null && hasReceiver != null) {
            if (!hasReceiver({ pay(4L) }, requiredBounds::canReach)) {
                observe("numericalProofLearningReceiverDeclines")
                return
            }
            observe("numericalProofLearningReceivers")
        }
        if (!pay(entries.size * (1L + restrictionCount))) return
        if (entries.any { !it.rejected && it.proof.scope == proof.scope && it.proof.claim == proof.claim }) {
            metrics.duplicateEntries++
            return
        }
        val anchors = anchors(condition, kind)
        val value = ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        if (stop()) return
        if (entries.size == MAX_ENTRIES) evict()
        val entry = Entry(proof, kind, value, anchors, requiredBounds, reduced)
        entries.addLast(entry)
        metrics.indexedEntries++
        for (anchor in anchors) {
            val bucket = indexed[anchor] ?: arrayListOf<Entry>().also { indexed.put(anchor, it) }
            bucket += entry
        }
    }

    private fun checkScope(entry: Entry): Boolean {
        if (entry.rejected) return false
        val reduced = entry.unchecked ?: return true
        val proof = entry.proof
        val premises = reduced.capture(source, ::pay) ?: return false
        val shape = 1L + premises.work + premises.rows.size
        if (!pay(shape, 48L * shape)) return false
        observe("numericalProofLearningScopeChecks")
        val projection = source.projectPremises(proof.scope, premises.rows) ?: return false
        val maxPolls = minOf(4_096L, funding.availableWork / 8L)
        var polls = 0L
        val checking = ExecutionControl { ++polls > maxPolls || !pay(1L) }
        val checked = if (proof.scope.condition.integerRows.isEmpty() &&
            (proof.claim == SourceClaim.Refutation || source.affineObjectiveAvailable) &&
            !projection.hasBooleanCoordinates) {
            // The reduced affine derivation already targets this projection when no substitution is needed.
            observe("numericalProofLearningDirectScopeChecks")
            SourceEvidenceVerifier(projection, maximumSteps = 4_096).verify(
                proof.copy(derivation = reduced.affineDerivation), checking)
        } else SourceEvidenceVerifier(projection.withLinearAuthority(), maximumSteps = 4_096).verify(proof, checking)
        if (checked is SourceEvidenceCheck.Rejected) {
            entry.rejected = true
            entry.unchecked = null
        }
        if (checked != SourceEvidenceCheck.Checked || stop()) return false
        entry.unchecked = null
        lifecycle.note(entry.kind, LearnedStage.Admitted)
        return true
    }

    private fun twoRequiredBounds(condition: SourceCondition): TwoRequiredBounds? {
        val root = source.scope.condition
        if (!pay(1L + condition.coordinateRestrictionCount + condition.integerRowStorageEntries)) return null
        if (!root.impliesBooleanAndRows(condition)) return null
        var first: Restriction? = null
        var second: Restriction? = null
        condition.forEachNumericBound { coordinate, endpoint, upper ->
            if (endpoint != root.boundValue(coordinate, upper)) {
                if (second != null || !pay(1L, 64L)) return null
                val bound = Restriction(coordinate, endpoint, upper)
                if (first == null) first = bound else second = bound
            }
        }
        val firstBound = first ?: return null
        val secondBound = second ?: return null
        if (!pay(1L, 64L)) return null
        return TwoRequiredBounds(firstBound, secondBound)
    }

    private fun anchors(condition: SourceCondition, kind: LearnedKind): LongArray {
        val root = source.scope.condition
        var first = NO_BOUND_ANCHOR
        var second = NO_BOUND_ANCHOR
        var firstSize = Int.MAX_VALUE
        var secondSize = Int.MAX_VALUE
        condition.forEachNumericBound { coordinate, endpoint, upper ->
            if (endpoint != root.boundValue(coordinate, upper)) {
                val key = side(coordinate, upper)
                val size = indexed[key]?.size ?: 0
                if (size < firstSize) {
                    second = first
                    secondSize = firstSize
                    first = key
                    firstSize = size
                } else if (size < secondSize) {
                    second = key
                    secondSize = size
                }
            }
        }
        // Whole-region cutoffs must satisfy even a single anchor. An infeasibility unit may miss one.
        if (wholeRegionsOnly || kind == LearnedKind.SourceCutoff) return longArrayOf(first)
        return if (second == NO_BOUND_ANCHOR) longArrayOf(NO_BOUND_ANCHOR) else longArrayOf(first, second)
    }

    fun find(condition: SourceCondition, allowUnit: Boolean = true, incumbent: () -> BigFraction?): Match? =
        offer(condition, allowUnit, deferUnits = false, incumbent) as? Match

    fun offer(
        condition: SourceCondition, allowUnit: Boolean, deferUnits: Boolean, incumbent: () -> BigFraction?,
    ): Offer? = recordMatchWork { findOffer(condition, allowUnit && !wholeRegionsOnly, deferUnits, incumbent) }

    private inline fun <T> recordMatchWork(block: () -> T): T {
        val before = spent
        val priorScopeWork = cutoffRetention.scopeWork + infeasibilityRetention.scopeWork
        try {
            return block()
        } finally {
            val scopeWork = cutoffRetention.scopeWork + infeasibilityRetention.scopeWork - priorScopeWork
            matchWork += spent - before - scopeWork
        }
    }

    private fun findOffer(
        condition: SourceCondition, allowUnit: Boolean, deferUnits: Boolean, incumbent: () -> BigFraction?,
    ): Offer? {
        val root = source.scope.condition
        if (entries.isEmpty() || !pay(1L + condition.coordinateRestrictionCount)) return null
        lookup++
        var selected: Entry? = null
        var unit: Pair<Entry, Restriction>? = null
        fun scan(
            bucket: List<Entry>, coordinate: SourceCoordinate? = null,
            endpoint: BigFraction = BigFraction.ZERO, upper: Boolean = false,
        ): Boolean {
            for (index in bucket.lastIndex downTo 0) {
                val entry = bucket[index]
                if (entry.visited == lookup || entry.rejected) continue
                val required = entry.proof.scope.condition
                if (coordinate != null) {
                    if (!pay(1L)) return false
                    val anchor = checkNotNull(required.boundValue(coordinate, upper))
                    if (if (upper) endpoint > anchor else endpoint < anchor) continue
                }
                entry.visited = lookup
                val requiredBounds = entry.requiredBounds
                val work = if (requiredBounds != null) 2L else
                    1L + required.coordinateRestrictionCount + required.integerRowStorageEntries
                if (!pay(work)) return false
                if (entry.kind == LearnedKind.SourceCutoff) {
                    val standing = incumbent() ?: continue
                    val value = checkNotNull(entry.value)
                    if (if (minimizes) value < standing else value > standing) continue
                }
                val offerUnit = allowUnit && unit == null && !entry.unitOffered &&
                    entry.kind == LearnedKind.SourceRefutation
                val fit = if (requiredBounds == null) fitRegion(condition, required, offerUnit)
                else WholeRegion.takeIf { requiredBounds.holds(condition) }
                when (fit) {
                    WholeRegion -> {
                        selected = entry
                        return true
                    }
                    is Restriction -> unit = entry to fit
                    null -> Unit
                }
            }
            return true
        }
        val unanchored = indexed[NO_BOUND_ANCHOR]
        if (unanchored != null && !scan(unanchored)) return null
        condition.forEachNumericBound { coordinate, endpoint, upper ->
            if (selected == null) {
                val bucket = indexed[side(coordinate, upper)]
                if (bucket != null && !scan(bucket, coordinate, endpoint, upper)) return null
            }
        }
        val selectedEntry = selected ?: unit?.first ?: return null
        val rootWork = 1L + root.coordinateRestrictionCount + root.integerRowStorageEntries
        if (!pay(rootWork) || !condition.implies(root)) return null
        val missing = if (selected == null) unit?.second else null
        if (missing == null || !deferUnits) return match(condition, selectedEntry, missing)
        if (!pay(1L, 192L)) return null
        selectedEntry.unitOffered = true
        return DeferredUnit(missing) {
            if (selectedEntry.retired) null else recordMatchWork { match(condition, selectedEntry, missing) }
        }
    }

    private fun fitRegion(condition: SourceCondition, required: SourceCondition, allowUnit: Boolean): RegionFit? {
        if (!condition.impliesBooleanAndRows(required)) return null
        var missingCoordinate: SourceCoordinate? = null
        var missingEndpoint = BigFraction.ZERO
        var missingUpper = false
        required.forEachNumericBound { coordinate, endpoint, upper ->
            val current = condition.boundValue(coordinate, upper)
            if (current != null && (if (upper) current <= endpoint else current >= endpoint)) return@forEachNumericBound
            if (!allowUnit || missingCoordinate != null || coordinate.kind != SourceCoordinate.Kind.Integer ||
                endpoint.den != BIG_ONE) {
                return null
            }
            val opposite = condition.boundValue(coordinate, !upper)
            if (opposite != null && (if (upper) opposite > endpoint else opposite < endpoint)) return null
            missingCoordinate = coordinate
            missingEndpoint = endpoint
            missingUpper = upper
        }
        val coordinate = missingCoordinate ?: return WholeRegion
        if (!pay(1L, 128L)) return null
        return Restriction(coordinate, missingEndpoint, missingUpper)
    }

    private fun match(condition: SourceCondition, entry: Entry, missing: Restriction?): Match? {
        val bytes = 192L + 64L * condition.coordinateRestrictionCount + if (missing == null) 0L else 128L
        val metrics = if (entry.kind == LearnedKind.SourceCutoff) cutoffRetention else infeasibilityRetention
        val cached = entry.checked
        val before = spent
        val checked = checkScope(entry)
        metrics.scopeWork += spent - before
        if (!checked || !pay(1L, bytes)) return null
        if (entry.requiredBounds != null) observe("numericalProofLearningTwoBoundMatches")
        if (cached) metrics.cachedMatches++
        val derivation = if (entry.kind == LearnedKind.SourceCutoff) SourceBoundImport(entry.proof)
        else SourceDerivation.Import(entry.proof)
        val proved = missing?.let { condition.bound(it.coordinate, it.endpoint, it.upper) } ?: condition
        val evidence = SourceEvidence(source.scope.copy(condition = proved), entry.proof.claim, derivation)
        if (missing != null) entry.unitOffered = true
        lifecycle.note(entry.kind, LearnedStage.Asserted)
        return Match(entry.kind, evidence, missing)
    }

    fun consumed(match: Match) {
        lifecycle.note(match.kind, LearnedStage.Consumed)
        val scope = if (match.kind == LearnedKind.SourceCutoff) "Cutoff" else "Infeasible"
        val use = if (match.missing == null) "Closure" else "UnitSplit"
        observe("numericalProofLearning$scope$use")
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
        val entry = entries.removeFirst()
        entry.retired = true
        for (anchor in entry.anchors) {
            val bucket = checkNotNull(indexed[anchor])
            bucket.removeAt(0)
            if (bucket.isEmpty()) indexed.remove(anchor)
        }
        if (entry.checked) lifecycle.note(entry.kind, LearnedStage.Retired)
    }

    private fun side(coordinate: SourceCoordinate, upper: Boolean): Long =
        (coordinate.id.toLong() shl 3) + (coordinate.kind.ordinal shl 1) + (if (upper) 1 else 0)

    fun clear() {
        while (entries.isNotEmpty()) evict()
    }

    private companion object {
        const val MAX_ENTRIES = 32
        const val MAX_WORK = 160_000L
        const val NO_BOUND_ANCHOR = -1L
    }
}
