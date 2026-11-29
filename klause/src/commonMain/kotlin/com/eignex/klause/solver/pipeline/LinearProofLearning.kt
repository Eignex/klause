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
import com.eignex.util.numbers.BigFraction

internal class LinearProofLearning(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val observe: (String) -> Unit,
) {
    internal class Match internal constructor(
        internal val kind: LearnedKind, val evidence: SourceEvidence,
    )

    private class Entry(
        val proof: SourceEvidence, val kind: LearnedKind, val value: BigFraction?,
        val anchor: Long,
    )

    private val entries = ArrayDeque<Entry>()
    private val indexed = MutableLongObjectMap<MutableList<Entry>>()
    private val lifecycle = LearnedLifecycle()
    private val minimizes = source.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var spent = 0L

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
        val reduced = reduceLinearProofScope(source, evidence, ::pay) ?: return
        val proof = reduced.evidence
        val condition = proof.scope.condition
        val restrictionCount = condition.coordinateRestrictionCount
        if (restrictionCount > 40L || !pay(restrictionCount + 1L)) return
        if (!pay(entries.size * (1L + restrictionCount)) ||
            entries.any { it.proof.scope == proof.scope && it.proof.claim == proof.claim }) return
        val shape = 1L + 3L * source.coordinateCount + reduced.premiseWork
        if (!pay(shape, 256L + 48L * shape + 64L * restrictionCount)) return
        val projection = SourceProofContext(proof.scope, source.coordinates, reduced.premises,
            source.objective.takeIf { source.affineObjectiveAvailable }, source.objectiveConstant,
            semantics = source.semantics).withLinearAuthority()
        val maxPolls = minOf(4_096L, funding.availableWork / 8L)
        var polls = 0L
        val checked = SourceEvidenceVerifier(projection, maximumSteps = 4_096).verify(proof,
            ExecutionControl { ++polls > maxPolls || !pay(1L) })
        if (checked != SourceEvidenceCheck.Checked || stop()) return
        var anchor = NO_BOUND_ANCHOR
        var bucketSize = Int.MAX_VALUE
        condition.forEachNumericBound { coordinate, endpoint, upper ->
            val key = side(coordinate, upper)
            val size = indexed[key]?.size ?: 0
            if (size < bucketSize && endpoint != source.scope.condition.boundValue(coordinate, upper)) {
                anchor = key
                bucketSize = size
            }
        }
        if (entries.size == MAX_ENTRIES) evict()
        val entry = Entry(proof, kind, ((claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value, anchor)
        entries.addLast(entry)
        val bucket = indexed[anchor] ?: arrayListOf<Entry>().also { indexed.put(anchor, it) }
        bucket += entry
        lifecycle.note(kind, LearnedStage.Admitted)
    }

    fun find(condition: SourceCondition, incumbent: () -> BigFraction?): Match? {
        if (entries.isEmpty() || !pay(1L + condition.coordinateRestrictionCount)) return null
        var selected: Entry? = null
        fun scan(bucket: List<Entry>): Boolean {
            for (index in bucket.lastIndex downTo 0) {
                val entry = bucket[index]
                val required = entry.proof.scope.condition
                if (!pay(1L + required.coordinateRestrictionCount + required.integerRowStorageEntries)) return false
                if (!condition.implies(required)) continue
                if (entry.kind == LearnedKind.SourceCutoff) {
                    val standing = incumbent() ?: continue
                    val value = checkNotNull(entry.value)
                    if (if (minimizes) value < standing else value > standing) continue
                }
                selected = entry
                return true
            }
            return true
        }
        val unanchored = indexed[NO_BOUND_ANCHOR]
        if (unanchored != null && !scan(unanchored)) return null
        condition.forEachNumericBound { coordinate, _, upper ->
            if (selected == null) {
                val bucket = indexed[side(coordinate, upper)]
                if (bucket != null && !scan(bucket)) return null
            }
        }
        return selected?.let { match(condition, it) }
    }

    private fun match(condition: SourceCondition, entry: Entry): Match? {
        if (!pay(1L, 192L + 64L * condition.coordinateRestrictionCount)) return null
        val derivation = if (entry.kind == LearnedKind.SourceCutoff) SourceBoundImport(entry.proof)
        else SourceDerivation.Import(entry.proof)
        val evidence = SourceEvidence(source.scope.copy(condition = condition), entry.proof.claim, derivation)
        lifecycle.note(entry.kind, LearnedStage.Asserted)
        return Match(entry.kind, evidence)
    }

    fun consumed(match: Match) {
        lifecycle.note(match.kind, LearnedStage.Consumed)
        val scope = if (match.kind == LearnedKind.SourceCutoff) "Cutoff" else "Infeasible"
        observe("numericalProofLearning${scope}Closure")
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
        val bucket = checkNotNull(indexed[entry.anchor])
        bucket.removeAt(0)
        if (bucket.isEmpty()) indexed.remove(entry.anchor)
        lifecycle.note(entry.kind, LearnedStage.Retired)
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
