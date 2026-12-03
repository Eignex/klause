package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRefutationImport
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedLifecycle
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableLongObjectMap

internal enum class SourceProofLearning {
    Automatic,
    Disabled,
    Withheld,
}

internal class CompactFrontierRefutations(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
) {
    private class Entry(
        val bounds: CompactRefutation.Bounds,
        val proof: SourceEvidence,
        val key: Long,
        val epoch: Long,
    )

    private class Pending(
        val bounds: CompactRefutation.Bounds, val origin: SourceCondition, val proof: SourceEvidence?,
    )

    private val root = source.scope.condition
    private val lifecycle = LearnedLifecycle()
    private val entries = ArrayDeque<Entry>()
    private val indexed = MutableLongObjectMap<MutableList<Entry>>()
    private val watched = MutableLongObjectMap<MutableList<Entry>>()
    private var pending: Pending? = null
    private var work = 0L
    private var matching = 0L
    private var retention = 0L
    private var verification = 0L
    private var retained = 0L
    private var materialized = 0L
    private var cached = 0L
    private var producerChecks = 0L
    private var firstProducers = 0L
    private var incrementalMisses = 0L
    private var incrementalUniqueMatches = 0L
    var completeMiss = -1L
        private set

    fun observations(): Map<String, Long> = lifecycle.snapshot() + mapOf(
        "numericalProofLearningWork" to work,
        "numericalProofLearningMatchWork" to matching,
        "numericalProofLearningInfeasibilityRetentionWork" to retention,
        "numericalProofLearningInfeasibilityScopeWork" to verification,
        "numericalProofLearningInfeasibilityIndexedEntries" to retained,
        "numericalProofLearningCompactEntries" to retained,
        "numericalProofLearningCompactMaterializations" to materialized,
        "numericalProofLearningInfeasibilityCachedMatches" to cached,
        "numericalProofLearningProducerImports" to producerChecks,
        "numericalProofLearningFirstProducerEntries" to firstProducers,
        "numericalProofLearningIncrementalMisses" to incrementalMisses,
        "numericalProofLearningIncrementalUniqueMatches" to incrementalUniqueMatches,
    )

    fun establish(evidence: SourceEvidence): SourceEvidence? {
        val before = work
        val beforeVerification = verification
        try {
            val refutation = compactRefutation(source, evidence, ::pay) ?: return null
            lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Constructed)
            val duplicates = duplicateBucket(refutation.bounds)
            if (!pay(5L + (duplicates?.size ?: 0) * 2L, 640L)) return null
            val existing = duplicates?.firstOrNull { it.bounds == refutation.bounds }
            val priorProducer = pending?.takeIf { it.bounds == refutation.bounds }
            val proof = existing?.proof ?: priorProducer?.proof ?: prove(refutation) ?: return null
            val premises = proof.scope.condition
            val shape = 1L + premises.coordinateRestrictionCount + premises.integerRowStorageEntries
            if (!pay(shape, 192L) || !evidence.scope.condition.implies(premises) || stop()) return null
            if (existing == null) confirm(refutation.bounds, evidence.scope.condition, proof, priorProducer)
            producerChecks++
            return SourceEvidence(evidence.scope, SourceClaim.Refutation, SourceRefutationImport(proof))
        } finally {
            retention += work - before - (verification - beforeVerification)
        }
    }

    fun retainChecked(evidence: SourceEvidence) {
        val before = work
        val beforeVerification = verification
        try {
            val refutation = compactRefutation(source, evidence, ::pay) ?: return
            lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Constructed)
            val bounds = refutation.bounds
            val origin = evidence.scope.condition
            val duplicates = duplicateBucket(bounds)
            if (!pay(5L + (duplicates?.size ?: 0) * 2L, 192L) ||
                duplicates?.any { it.bounds == bounds } == true
            ) return
            val previous = pending
            if (previous == null || previous.bounds != bounds) {
                remember(bounds, origin, null)
                return
            }
            val comparison = 1L + origin.coordinateRestrictionCount + origin.integerRowStorageEntries
            if (!pay(comparison) || previous.origin == origin) return
            val proof = prove(refutation) ?: return
            if (stop()) return
            pending = null
            retain(bounds, proof)
        } finally {
            retention += work - before - (verification - beforeVerification)
        }
    }

    private fun duplicateBucket(bounds: CompactRefutation.Bounds): List<Entry>? {
        val first = watched[bounds.first.key]
        val second = watched[bounds.second.key]
        return if ((first?.size ?: 0) <= (second?.size ?: 0)) first else second
    }

    private fun confirm(
        bounds: CompactRefutation.Bounds, origin: SourceCondition, proof: SourceEvidence, priorProducer: Pending?,
    ) {
        if (priorProducer != null) {
            val comparison = 1L + origin.coordinateRestrictionCount + origin.integerRowStorageEntries
            if (!pay(comparison) || priorProducer.origin == origin || stop()) return
            pending = null
            retain(bounds, proof)
            return
        }
        remember(bounds, origin, proof)
    }

    private fun remember(bounds: CompactRefutation.Bounds, origin: SourceCondition, proof: SourceEvidence?) {
        if (entries.size == MAX_ENTRIES) evict()
        pending = Pending(bounds, origin, proof)
        firstProducers++
    }

    private fun retain(bounds: CompactRefutation.Bounds, proof: SourceEvidence) {
        val first = bounds.first.key
        val second = bounds.second.key
        val key = if ((indexed[first]?.size ?: 0) <= (indexed[second]?.size ?: 0)) first else second
        val entry = Entry(bounds, proof, key, ++retained)
        val bucket = indexed[key] ?: arrayListOf<Entry>().also { indexed.put(key, it) }
        entries.addLast(entry)
        bucket += entry
        watch(first, entry)
        watch(second, entry)
        lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Admitted)
    }

    fun find(condition: SourceCondition, parentMiss: Long = -1L, changedSide: Long = -1L): SourceEvidence? {
        completeMiss = -1L
        val before = work
        try {
            val entry = select(condition, parentMiss, changedSide) ?: return null
            val workToCheckRoot = 1L + root.coordinateRestrictionCount + root.integerRowStorageEntries
            if (!pay(workToCheckRoot) || !condition.implies(root)) return null
            if (!pay(1L, 192L + 64L * condition.coordinateRestrictionCount)) return null
            cached++
            lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Asserted)
            return SourceEvidence(source.scope.copy(condition = condition), SourceClaim.Refutation,
                SourceRefutationImport(entry.proof))
        } finally {
            matching += work - before
        }
    }

    private fun select(condition: SourceCondition, parentMiss: Long, changedSide: Long): Entry? {
        if (entries.isEmpty()) {
            completeMiss = retained
            return null
        }
        return if (parentMiss >= 0L && changedSide >= 0L) selectDelta(condition, parentMiss, changedSide)
        else selectFull(condition)
    }

    private fun selectFull(condition: SourceCondition): Entry? {
        if (!pay(1L + condition.coordinateRestrictionCount)) return null
        condition.forEachNumericBound { coordinate, _, upper ->
            val bucket = indexed[CompactRefutation.Side.key(coordinate, upper)] ?: return@forEachNumericBound
            for (index in bucket.lastIndex downTo 0) {
                val entry = bucket[index]
                if (!pay(2L)) return null
                if (entry.bounds.holds(condition)) return entry
            }
        }
        completeMiss = retained
        return null
    }

    private fun selectDelta(condition: SourceCondition, parentMiss: Long, changedSide: Long): Entry? {
        if (!pay(1L)) return null
        // The parent ruled out older entries. An existing pair can only gain a match on the changed side.
        var match: Entry? = null
        val affected = watched[changedSide]
        if (affected != null) {
            for (index in affected.lastIndex downTo 0) {
                val entry = affected[index]
                if (entry.epoch > parentMiss) continue
                if (!pay(2L)) return null
                if (!entry.bounds.holds(condition)) continue
                if (match != null) return selectFull(condition)
                match = entry
            }
        }
        for (index in entries.lastIndex downTo 0) {
            val entry = entries[index]
            if (entry.epoch <= parentMiss) break
            if (!pay(2L)) return null
            if (!entry.bounds.holds(condition)) continue
            if (match != null) return selectFull(condition)
            match = entry
        }
        if (match == null) {
            completeMiss = retained
            incrementalMisses++
        } else {
            incrementalUniqueMatches++
        }
        return match
    }

    private fun prove(refutation: CompactRefutation): SourceEvidence? {
        val before = work
        try {
            val shape = 2L + root.coordinateRestrictionCount
            if (!pay(shape, 160L + 64L * shape)) return null
            val proof = SourceEvidence(source.scope.copy(condition = refutation.bounds.condition(root)),
                SourceClaim.Refutation, refutation.derivation)
            materialized++
            if (!pay(1L, 128L)) return null
            val context = source.view(proof.scope, checker = null)
            val checked = SourceEvidenceVerifier(context, maximumSteps = 4096).verify(
                proof.copy(derivation = refutation.derivation.conflict), checkingControl())
            return proof.takeIf { checked == SourceEvidenceCheck.Checked && !stop() }
        } finally {
            verification += work - before
        }
    }

    private fun checkingControl(): ExecutionControl {
        val maxPolls = minOf(4096L, funding.availableWork / 8L)
        var polls = 0L
        return ExecutionControl { ++polls > maxPolls || !pay(1L) }
    }

    private fun pay(units: Long, bytes: Long = 0L): Boolean {
        if (stop() || units >= funding.availableWork / 8L || units > MAX_WORK - work ||
            bytes > funding.remainingAllocation / 8L
        ) return false
        budget.observe(conflictCertification = units)
        funding.charge(0L, bytes)
        work += units
        return true
    }

    private fun evict() {
        val entry = entries.removeFirst()
        val bucket = checkNotNull(indexed[entry.key])
        bucket.removeAt(0)
        if (bucket.isEmpty()) indexed.remove(entry.key)
        val bounds = entry.bounds
        unwatch(bounds.first.key)
        unwatch(bounds.second.key)
        lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Retired)
    }

    private fun watch(key: Long, entry: Entry) {
        val bucket = watched[key] ?: arrayListOf<Entry>().also { watched.put(key, it) }
        bucket += entry
    }

    private fun unwatch(key: Long) {
        val bucket = checkNotNull(watched[key])
        bucket.removeAt(0)
        if (bucket.isEmpty()) watched.remove(key)
    }

    fun consumed() = lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Consumed)

    fun clear() {
        while (entries.isNotEmpty()) evict()
        pending = null
    }

    private companion object {
        const val MAX_ENTRIES = 32
        const val MAX_WORK = 160_000L
    }
}
