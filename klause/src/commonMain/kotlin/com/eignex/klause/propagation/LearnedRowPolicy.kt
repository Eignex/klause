package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedLifecycle
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.OriginCounts
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// The policy columns every learned row store keeps, whichever engine owns the row's payload and watches.
internal object LearnedRowColumn {
    const val LBD = 0
    const val PERMANENT = 1
    const val TIER = 2
    const val BOOL_REASONS = 3
    const val STAGES = 4
    const val ORIGIN = 5
}

// The bits of [LearnedRowColumn.STAGES].
internal object LearnedRowStage {
    const val ASSERTED = 1
    const val CONSUMED = 2
    const val PENDING_ATTACH = 4
    const val RETIRED = 8
    const val PURE_BOOL = 16
    const val USED = 32
    const val MISMATCHED_LEVEL_PIN = 64
    const val RECHECK_QUEUED = 128
}

// The quality, lifetime and use marks of one engine's learned rows, and the resumable cap pass that retires them.
// The engine keeps the payloads, watches and pending work, and decides which rows a reason still holds.
internal open class LearnedRowPolicy(val rows: LearnedPolicyRows, val lifecycle: LearnedLifecycle) {
    val capCandidates = IntArrayList(1)
    val capRanking = LearnedCapRanking(capCandidates)
    var permanentClauseCount = 0
    var retiredCount = 0
    var pendingReleases = 0
        private set
    var capCalls = 0L
    var capWork = 0L
    var capVisits = 0L
    var capBoundaryDefers = 0L
    var capPreparationDefers = 0L

    val importUses = OriginCounts()
    var retainedQueryUses = 0L

    val size: Int get() = rows.size
    val activeCount: Int get() = size - retiredCount

    fun lbdOf(index: Int): Int = rows[index, LearnedRowColumn.LBD]
    fun permanentOf(index: Int): Boolean = rows[index, LearnedRowColumn.PERMANENT] == 1
    fun originOf(index: Int): Int = rows[index, LearnedRowColumn.ORIGIN]
    fun admissionKeyOf(index: Int): Long = rows.admission(index)
    fun tierOf(index: Int): ClauseTier = ClauseTier.entries[rows[index, LearnedRowColumn.TIER]]
    fun retiredOf(index: Int): Boolean = hasStage(index, LearnedRowStage.RETIRED)
    fun usedOf(index: Int): Boolean = hasStage(index, LearnedRowStage.USED)

    fun hasStage(index: Int, stage: Int): Boolean = rows[index, LearnedRowColumn.STAGES] and stage != 0

    fun addStage(index: Int, stage: Int) {
        rows[index, LearnedRowColumn.STAGES] = rows[index, LearnedRowColumn.STAGES] or stage
    }

    // A released row reads as retired with no other stage set and has no slot to write.
    fun clearStage(index: Int, stage: Int) {
        if (!hasStage(index, stage)) return
        rows[index, LearnedRowColumn.STAGES] = rows[index, LearnedRowColumn.STAGES] and stage.inv()
    }

    // Lowers the row's LBD to [lbd]; false when it was already as good.
    fun lowerLbd(index: Int, lbd: Int): Boolean {
        if (lbd >= lbdOf(index)) return false
        rows[index, LearnedRowColumn.LBD] = lbd
        return true
    }

    fun setTierOf(index: Int, tier: ClauseTier) {
        if (!retiredOf(index)) rows[index, LearnedRowColumn.TIER] = tier.ordinal
    }

    fun clearUsed(index: Int) {
        if (!retiredOf(index)) clearStage(index, LearnedRowStage.USED)
    }

    // Marks the row used since the last reduction; true on the first use of its lifetime.
    fun noteUse(index: Int, kind: LearnedKind): Boolean {
        val first = !hasStage(index, LearnedRowStage.CONSUMED)
        if (first) {
            addStage(index, LearnedRowStage.CONSUMED)
            if (originOf(index) == RETAINED_QUERY_ORIGIN) retainedQueryUses++
            lifecycle.note(kind, LearnedStage.Consumed)
        }
        if (!usedOf(index)) importUses.note(originOf(index))
        addStage(index, LearnedRowStage.USED)
        return first
    }

    fun boolReasonsOf(index: Int): Int = rows[index, LearnedRowColumn.BOOL_REASONS]

    fun addBoolReasons(index: Int, delta: Int) {
        val count = boolReasonsOf(index) + delta
        check(count >= 0)
        rows[index, LearnedRowColumn.BOOL_REASONS] = count
    }

    // Offers the row to cap passes and returns the work of growing the candidate list.
    fun addCapCandidate(index: Int): Long {
        val full = capCandidates.size == capCandidates.borrowBackingArray().size
        val growth = if (full) capCandidates.size * 3L else 0L
        capCandidates.add(index)
        return growth
    }

    // Counts a retired row that a compaction kept and queues its columns for release.
    fun restoreRetired(index: Int) {
        retiredCount++
        pendingReleases++
        rows.enqueueRetired(index)
    }

    open fun retire(index: Int, kind: LearnedKind) {
        check(!permanentOf(index) && !retiredOf(index))
        addStage(index, LearnedRowStage.RETIRED)
        restoreRetired(index)
        lifecycle.note(kind, LearnedStage.Retired)
    }

    // Forgets every count and suspended cap step before a compaction registers the survivors again.
    open fun resetCapIndex(): Long {
        permanentClauseCount = 0
        retiredCount = 0
        pendingReleases = 0
        capCandidates.clear()
        capRanking.reset()
        return rows.resetRetirements()
    }

    // Releases the policy columns of retired rows, at [rowWork] each, and the pages they empty.
    fun sweepRetiredRows(budget: ReclamationPreparation, rowWork: Long) {
        if (rows.hasEmptyReservation) {
            budget.fund(12L, 16L)
            rows.releaseEmptyReservation()
            budget.advanced()
        }
        while (rows.hasRetiredRows) {
            budget.fund(rowWork, 16L)
            rows.releaseRetired()
            pendingReleases--
            budget.advanced()
        }
        rows.sweepDirectory(budget)
    }

    open fun capWindowStatistics(): Map<String, Long> = if (capCalls == 0L) emptyMap() else mapOf(
        "learnedCapCalls" to capCalls,
        "learnedCapWork" to capWork,
        "learnedCapVisits" to capVisits,
        "learnedCapBoundaryDefers" to capBoundaryDefers,
        "learnedCapPreparationDefers" to capPreparationDefers,
        "learnedCapRankedPasses" to capRanking.passes,
        "learnedCapPermanentClauses" to permanentClauseCount.toLong(),
        "learnedCapRetainedSlots" to size.toLong(),
        "learnedCapRetiredSlots" to retiredCount.toLong(),
        "learnedCapActiveClauses" to activeCount.toLong(),
    )
}

// The part of a cap pass's row policy that reads only the shared columns.
internal abstract class LearnedRowCapPolicy(private val policy: LearnedRowPolicy) : LearnedCapPolicy {
    override fun alive(index: Int): Boolean = !policy.retiredOf(index)
    override fun lbd(index: Int): Int = policy.lbdOf(index)
    override fun visited() {
        policy.capVisits++
    }
}

// Runs one funded window of [policy]'s cap pass and returns how many rows it retired.
internal fun PropagationState.runCapWindow(
    policy: LearnedRowPolicy,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    pass: (ReclamationPreparation) -> Boolean,
): Int {
    val budget = ReclamationPreparation(maxWork, maxScratchBytes, cancelled) {
        work += it
        policy.capWork += it
    }
    val before = policy.retiredCount
    val completed = try {
        budget.visit(0L, 64L)
        pass(budget)
    } catch (_: ReclamationPreparation.Deferred) {
        // Heap steps and completed retirements keep their handles, so the next window continues from them.
        false
    }
    if (completed) learnedCapPassAdmissions = nextLearnedAdmissionKey else policy.capPreparationDefers++
    return policy.retiredCount - before
}
