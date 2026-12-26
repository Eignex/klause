package com.eignex.klause.bnb.linear

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRefutationImport
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedLifecycle
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.saturatedAdd

internal class CompactFrontierRefutations(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    tuning: BnbTuning = BnbTuning.DEFAULT,
) {
    private val maxEntries = tuning.frontierRefutationMaxEntries
    private val workDivisor = tuning.frontierRefutationWorkDivisor
    private val compactMaxDepth = tuning.compactRefutationMaxDepth
    private val compactMaxVisited = tuning.compactRefutationMaxVisited
    private class Entry(
        val bounds: CompactRefutation.Bounds,
        val proof: SourceEvidence,
        val key: Long,
        val epoch: Long,
    )

    private class Pending(
        val bounds: CompactRefutation.Bounds, val origin: SourceCondition, val proof: SourceEvidence,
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
            val refutation = compactRefutation(
                source,
                evidence,
                ::pay,
                maxDepth = compactMaxDepth,
                maxVisited = compactMaxVisited,
            ) ?: return null
            lifecycle.note(LearnedKind.SourceRefutation, LearnedStage.Constructed)
            val first = refutation.bounds.first.key
            val second = refutation.bounds.second.key
            val firstWatch = watched[first]
            val secondWatch = watched[second]
            val duplicates = if ((firstWatch?.size ?: 0) <= (secondWatch?.size ?: 0)) firstWatch else secondWatch
            if (!pay(5L + (duplicates?.size ?: 0) * 2L, 640L)) return null
            val existing = duplicates?.firstOrNull { it.bounds == refutation.bounds }
            val priorProducer = pending?.takeIf { it.bounds == refutation.bounds }
            val proof = existing?.proof ?: priorProducer?.proof ?: prove(refutation) ?: return null
            val premises = proof.scope.condition
            val shape = 1L + premises.coordinateRestrictionCount
            if (!pay(shape, 192L) || !evidence.scope.condition.implies(premises) || stop()) return null
            if (existing == null) confirm(refutation.bounds, evidence.scope.condition, proof, priorProducer)
            producerChecks++
            return SourceEvidence(evidence.scope, SourceClaim.Refutation, SourceRefutationImport(proof))
        } finally {
            retention += work - before - (verification - beforeVerification)
        }
    }

    private fun confirm(
        bounds: CompactRefutation.Bounds, origin: SourceCondition, proof: SourceEvidence, priorProducer: Pending?,
    ) {
        if (priorProducer != null) {
            val comparison = 1L + origin.coordinateRestrictionCount
            if (!pay(comparison) || priorProducer.origin == origin || stop()) return
            pending = null
            retain(bounds, proof)
            return
        }
        if (entries.size == maxEntries) evict()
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
            val workToCheckRoot = 1L + root.coordinateRestrictionCount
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
            val checked = SourceEvidenceVerifier(context).verify(
                proof.copy(derivation = refutation.derivation.conflict), checkingControl())
            return proof.takeIf { checked == SourceEvidenceCheck.Checked && !stop() }
        } finally {
            verification += work - before
        }
    }

    private fun remainingWorkAllowance(): Long =
        (saturatedAdd(funding.spent, funding.availableWork) / workDivisor - work).coerceAtLeast(0L)

    private fun checkingControl(): ExecutionControl {
        val allowance = minOf(remainingWorkAllowance(), funding.availableWork / workDivisor) / workDivisor
        var polls = 0L
        var charged = 0L
        var settled = 0L
        return ExecutionControl(
            Cancellation {
                val delta = (charged - settled).coerceAtLeast(0L)
                settled = charged
                polls++
                val step = saturatedAdd(delta, 1L)
                polls > allowance || charged > allowance || !pay(step)
            },
            WorkMeter { units -> charged = saturatedAdd(charged, units) },
        )
    }

    private fun pay(units: Long, bytes: Long = 0L): Boolean {
        if (stop() || units > remainingWorkAllowance() || units >= funding.availableWork / workDivisor ||
            bytes > funding.remainingAllocation / workDivisor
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
}
