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

internal typealias CutoffTrace = (String, SourceEvidence, SourceCondition, Long) -> Unit

internal class LinearProofLearning(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val allowCutoffUnits: Boolean,
    private val cutoffTrace: CutoffTrace? = null,
    private val deferFirstCutoff: Boolean = false,
    private val observe: (String) -> Unit,
) {
    internal class Match internal constructor(
        internal val kind: LearnedKind, val evidence: SourceEvidence, val missing: Restriction?,
        internal val activatedCutoff: Boolean,
    )

    internal sealed interface RegionFit

    private data object WholeRegion : RegionFit

    internal class Restriction(
        val coordinate: SourceCoordinate, val endpoint: BigFraction, val upper: Boolean,
    ) : RegionFit

    private class Entry(
        val proof: SourceEvidence, val kind: LearnedKind, val value: BigFraction?,
        val anchors: LongArray,
        var unchecked: ReducedLinearProof?,
        val activatedCutoff: Boolean,
    ) {
        var rejected = false
        var unitOffered = false
        var wholeMatched = false
        var firstCutoffReceiver: SourceCondition? = null
        var visited = 0L
        val checked: Boolean get() = unchecked == null && !rejected
    }

    private class RetentionMetrics {
        var work = 0L
        var reductionWork = 0L
        var declinedReductions = 0L
        var duplicateEntries = 0L
        var indexedEntries = 0L

        fun counts(kind: String): Map<String, Long> {
            val prefix = "numericalProofLearning" + kind
            return mapOf(
                (prefix + "RetentionWork") to work,
                (prefix + "ReductionWork") to reductionWork,
                (prefix + "DeclinedReductions") to declinedReductions,
                (prefix + "DuplicateEntries") to duplicateEntries,
                (prefix + "IndexedEntries") to indexedEntries,
            )
        }
    }

    private val entries = ArrayDeque<Entry>()
    private val indexed = MutableLongObjectMap<MutableList<Entry>>()
    private val lifecycle = LearnedLifecycle()
    private val minimizes = source.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var spent = 0L
    private var lookup = 0L
    private val cutoffRetention = RetentionMetrics()
    private val infeasibilityRetention = RetentionMetrics()

    fun observations(): Map<String, Long> = lifecycle.snapshot() +
        mapOf("numericalProofLearningWork" to spent) +
        cutoffRetention.counts("Cutoff") + infeasibilityRetention.counts("Infeasibility")

    fun retain(evidence: SourceEvidence, activatedCutoff: Boolean = false): Boolean {
        val claim = evidence.claim
        val kind = when (claim) {
            SourceClaim.Refutation -> LearnedKind.SourceRefutation
            is SourceClaim.Bound -> LearnedKind.SourceCutoff
            else -> return false
        }
        val metrics = if (kind == LearnedKind.SourceCutoff) cutoffRetention else infeasibilityRetention
        val before = spent
        try {
            val restrictions = evidence.scope.condition.coordinateRestrictionCount
            if (restrictions <= source.scope.condition.coordinateRestrictionCount ||
                !pay(1L)) return false
            if (activatedCutoff) observe("numericalProofLearningActivatedCutoffOffers")
            retain(evidence, kind, metrics, activatedCutoff)
            return true
        } finally {
            metrics.work += spent - before
        }
    }

    private fun retain(
        evidence: SourceEvidence, kind: LearnedKind, metrics: RetentionMetrics, activatedCutoff: Boolean,
    ) {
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
        if (!pay(entries.size * (1L + restrictionCount))) return
        if (entries.any { !it.rejected && it.proof.scope == proof.scope && it.proof.claim == proof.claim }) {
            metrics.duplicateEntries++
            return
        }
        val anchors = anchors(condition, kind)
        if (entries.size == MAX_ENTRIES) evict()
        val value = ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        val entry = Entry(proof, kind, value, anchors, reduced, activatedCutoff)
        entries.addLast(entry)
        metrics.indexedEntries++
        if (kind == LearnedKind.SourceCutoff) cutoffTrace?.invoke("indexed", proof, evidence.scope.condition, spent)
        for (anchor in anchors) {
            val bucket = indexed[anchor] ?: arrayListOf<Entry>().also { indexed.put(anchor, it) }
            bucket += entry
        }
    }

    private fun checkScope(entry: Entry): Boolean {
        if (entry.rejected) return false
        val reduced = entry.unchecked ?: return true
        fun cutoffMetric(stage: String) {
            if (entry.kind == LearnedKind.SourceCutoff) observe("numericalProofLearningCutoff" + stage)
        }
        cutoffMetric("Applicable")
        val proof = entry.proof
        val premises = reduced.capture(source, ::pay) ?: run {
            cutoffMetric("CaptureDeclined")
            return false
        }
        val shape = 1L + 3L * source.coordinateCount + premises.work
        if (!pay(shape, 48L * shape)) {
            cutoffMetric("ScopeFundingDeclined")
            return false
        }
        cutoffMetric("ScopeChecks")
        observe("numericalProofLearningScopeChecks")
        val coordinates = source.coordinates
        val projection = SourceProofContext(proof.scope, coordinates, premises.rows,
            source.objective.takeIf { source.affineObjectiveAvailable }, source.objectiveConstant,
            semantics = source.semantics)
        val maxPolls = minOf(4_096L, funding.availableWork / 8L)
        var polls = 0L
        val checking = ExecutionControl { ++polls > maxPolls || !pay(1L) }
        val checked = if (proof.scope.condition.integerRows.isEmpty() &&
            (proof.claim == SourceClaim.Refutation || source.affineObjectiveAvailable) &&
            coordinates.none { it.kind == SourceCoordinate.Kind.Boolean }) {
            // The reduced affine derivation already targets this projection when no substitution is needed.
            observe("numericalProofLearningDirectScopeChecks")
            SourceEvidenceVerifier(projection, maximumSteps = 4_096).verify(
                proof.copy(derivation = reduced.affineDerivation), checking)
        } else SourceEvidenceVerifier(projection.withLinearAuthority(), maximumSteps = 4_096).verify(proof, checking)
        if (checked is SourceEvidenceCheck.Rejected) {
            entry.rejected = true
            entry.unchecked = null
            cutoffMetric("ScopeRejected")
        } else if (checked != SourceEvidenceCheck.Checked) {
            cutoffMetric("ScopeIncomplete")
        }
        if (checked != SourceEvidenceCheck.Checked || stop()) return false
        entry.unchecked = null
        lifecycle.note(entry.kind, LearnedStage.Admitted)
        return true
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
        // Whole-region cutoffs must satisfy even a single anchor. A unit may miss one.
        if (kind == LearnedKind.SourceCutoff && !allowCutoffUnits) return longArrayOf(first)
        return if (second == NO_BOUND_ANCHOR) longArrayOf(NO_BOUND_ANCHOR) else longArrayOf(first, second)
    }

    fun find(
        condition: SourceCondition, allowUnit: Boolean = true, allowCutoffUnit: Boolean = true,
        incumbent: () -> BigFraction?,
    ): Match? {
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
                val work = 1L + required.coordinateRestrictionCount + required.integerRowStorageEntries
                if (!pay(work)) return false
                if (entry.kind == LearnedKind.SourceCutoff) {
                    val standing = incumbent() ?: continue
                    val value = checkNotNull(entry.value)
                    if (if (minimizes) value < standing else value > standing) continue
                }
                val offerUnit = allowUnit && unit == null && !entry.unitOffered &&
                    (entry.kind == LearnedKind.SourceRefutation ||
                        (allowCutoffUnits && allowCutoffUnit && entry.wholeMatched))
                when (val fit = fitRegion(condition, required, offerUnit)) {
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
        if (selectedEntry.kind == LearnedKind.SourceCutoff) {
            cutoffTrace?.invoke("compatible", selectedEntry.proof, condition, spent)
        }
        val rootWork = 1L + root.coordinateRestrictionCount + root.integerRowStorageEntries
        if (!pay(rootWork) || !condition.implies(root)) return null
        return match(condition, selectedEntry, if (selected == null) unit?.second else null)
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
        val cached = entry.checked
        val checked = checkScope(entry)
        if (entry.kind == LearnedKind.SourceCutoff) {
            val stage = if (cached) "cached" else if (checked) "checked" else "declined"
            cutoffTrace?.invoke(stage, entry.proof, condition, spent)
        }
        if (!checked) return null
        if (deferFirstCutoff && entry.kind == LearnedKind.SourceCutoff && missing == null && !entry.wholeMatched) {
            val first = entry.firstCutoffReceiver
            if (first == null || first == condition) {
                entry.firstCutoffReceiver = condition
                cutoffTrace?.invoke("await-distinct", entry.proof, condition, spent)
                observe("numericalProofLearningAwaitDistinctCutoffReceiver")
                return null
            }
        }
        if (!pay(1L, bytes)) return null
        val derivation = if (entry.kind == LearnedKind.SourceCutoff) SourceBoundImport(entry.proof)
        else SourceDerivation.Import(entry.proof)
        val proved = missing?.let { condition.bound(it.coordinate, it.endpoint, it.upper) } ?: condition
        val evidence = SourceEvidence(source.scope.copy(condition = proved), entry.proof.claim, derivation)
        if (missing == null) entry.wholeMatched = true else entry.unitOffered = true
        lifecycle.note(entry.kind, LearnedStage.Asserted)
        return Match(entry.kind, evidence, missing, entry.activatedCutoff)
    }

    fun consumed(match: Match) {
        traceMatch("consumed", match)
        lifecycle.note(match.kind, LearnedStage.Consumed)
        if (match.activatedCutoff) observe("numericalProofLearningActivatedCutoffClosures")
        val scope = if (match.kind == LearnedKind.SourceCutoff) "Cutoff" else "Infeasible"
        val use = if (match.missing == null) "Closure" else "UnitSplit"
        observe("numericalProofLearning$scope$use")
    }

    fun traceMatch(stage: String, match: Match) {
        val trace = cutoffTrace ?: return
        val import = match.evidence.derivation as? SourceBoundImport ?: return
        trace(stage, import.evidence, match.evidence.scope.condition, spent)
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
