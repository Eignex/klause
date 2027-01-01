package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.stats.ArmFailure
import com.eignex.klause.stats.ArmSchedule
import com.eignex.klause.stats.PortfolioStats
import com.eignex.klause.stats.SharingStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.suppressSafely

// Credit is posted per signal, each in its own unit, at any time and for any arm, including one that is not
// running; it waits until that arm's next segment settles it. An arm is scored on the rate it earned each signal
// at, per nanosecond or per charged work unit, against the pool this phase. A rate rather than a total
// keeps a long segment from scoring higher for being long, and comparing each signal only with itself puts
// signals in unrelated units on one scale without a hand-set weight.
//
// The pool's rate counts credit when it is posted, not when it settles: leaving out credit an arm has not yet
// collected would score every other arm as the only one earning nothing on that signal.
//
// An arm is scored only on the signals it earns: a signal its engine cannot produce says nothing about it. The
// pool's rate for a signal is likewise taken over the cost of the arms that can earn it.
internal class RewardLedger(
    private val arms: Int,
    private val earns: (arm: Int, signal: Signal) -> Boolean = { _, _ -> true },
) {
    private val pending = Array(Signal.entries.size) { DoubleArray(arms) }
    private val earnedByArm = Array(Signal.entries.size) { DoubleArray(arms) }
    private val earned = DoubleArray(Signal.entries.size)
    private val spentByArm = LongArray(arms)
    private val total = Array(Signal.entries.size) { DoubleArray(arms) }
    private val suppressed = Array(Signal.entries.size) { BooleanArray(arms) }

    fun suppress(arm: Int, signal: Signal) {
        suppressed[signal.ordinal][arm] = true
    }

    fun allow(arm: Int, signal: Signal) {
        suppressed[signal.ordinal][arm] = false
    }

    private fun eligible(arm: Int, signal: Signal): Boolean =
        earns(arm, signal) && !suppressed[signal.ordinal][arm]

    fun credit(arm: Int, signal: Signal, amount: Double) {
        if (amount <= 0.0 || !amount.isFinite()) return
        pending[signal.ordinal][arm] += amount
        earnedByArm[signal.ordinal][arm] += amount
        earned[signal.ordinal] += amount
        total[signal.ordinal][arm] += amount
    }

    // Each signal the arm can earn and the pool has earned this phase contributes its relative rate,
    // scaled by the fraction removed for violation. Reward is the mean over those signals.
    fun settle(arm: Int, cost: Long): Double {
        val segmentCost = cost.coerceAtLeast(1L)
        spentByArm[arm] += segmentCost
        return score(arm, segmentCost)
    }

    fun hasPending(arm: Int): Boolean = pending.any { it[arm] > 0.0 }

    fun pendingCreditOf(arm: Int): Map<String, Double> =
        Signal.entries.filter { pending[it.ordinal][arm] > 0.0 }
            .associate { it.name to pending[it.ordinal][arm] }

    // No work is charged: the credit came from other arms using what this one shared.
    fun settleIdle(arm: Int, overCost: Long): Double = score(arm, overCost.coerceAtLeast(1L))

    private fun score(arm: Int, segmentCost: Long): Double {
        var share = 0.0
        var signals = 0
        for (s in pending.indices) {
            val own = pending[s][arm]
            pending[s][arm] = 0.0
            val signal = Signal.entries[s]
            if (earned[s] <= 0.0 || !eligible(arm, signal)) continue
            signals++
            val othersCost = (0 until arms).sumOf { if (it != arm && eligible(it, signal)) spentByArm[it] else 0L }
            val ownRate = own / segmentCost
            val othersRate = if (othersCost > 0L) (earned[s] - earnedByArm[s][arm]) / othersCost else 0.0
            if (ownRate <= 0.0) continue
            val relativeRate = ownRate / (ownRate + othersRate)
            // A lone record setter wins the rate comparison even for a tiny reduction. Only the fraction
            // of the remaining violation removed is evidence of progress toward the first witness.
            share += if (signal == Signal.Violation) relativeRate * own.coerceAtMost(1.0) else relativeRate
        }
        return if (signals == 0) 0.0 else share / signals
    }

    // Over the whole run, unaffected by resetPhase.
    fun creditOf(arm: Int): Map<String, Double> =
        Signal.entries.filter { total[it.ordinal][arm] > 0.0 }.associate { it.name to total[it.ordinal][arm] }

    fun resetPhase() {
        for (row in pending) row.fill(0.0)
        for (row in earnedByArm) row.fill(0.0)
        earned.fill(0.0)
        spentByArm.fill(0L)
    }
}

@InternalKlauseApi
enum class Signal {
    // Before the run has an incumbent.
    FirstSolution,

    Improvement,

    // Rise of the pool's proven lower bound on the objective.
    Floor,

    RootFixings,

    // Share of the pool's record constraint violation a local-search arm removed.
    Violation,

    // Short learned clauses: the conflicts that teach a complete search most.
    Glue,

    // Uses other arms made of this arm's shared clauses, cuts and root bounds.
    ClauseUses,

    CutUses,

    BoundUses,

    // A source-authorized terminal accepted by the coordinator.
    ProofClosure,
}

internal val COUNTED_SIGNALS: Set<Signal> = setOf(Signal.FirstSolution, Signal.Improvement, Signal.Violation)

// What a complete search earns on its own; what it shares earns the rest.
internal val SEARCH_SIGNALS: Set<Signal> =
    setOf(Signal.FirstSolution, Signal.Improvement, Signal.RootFixings, Signal.Glue)

// Branch-and-bound backends that do not populate CP root-fixing or glue-clause counters; unless a backend
// actually emits those stats, grading it on them depresses its reward relative to pure-CP arms.
private val NO_CP_DIAGNOSTIC_BACKENDS: Set<String> = setOf("spatial-bnb")

// Graded credit a search earns before it has a solution to show. Root fixings are the one progress no later search
// undoes; counting the most the arm has shown keeps a re-seeded handle from earning the same fixings twice. Violation
// credit is the share of the pool's record removed, so matching the best so far earns nothing; it applies only before
// the first feasible incumbent so lower violation cannot compete with objective improvements.
internal class ProgressCredit(arms: Int) {
    private var recordRootFixed = 0.0
    private val glueSeen = DoubleArray(arms)
    private var recordViolation = Double.POSITIVE_INFINITY

    fun startSearch(arm: Int) {
        glueSeen[arm] = 0.0
    }

    // stats are cumulative for a resumable handle, else one segment's.
    fun observe(ledger: RewardLedger, arm: Int, stats: SolveStats, creditViolation: Boolean = true) {
        val fixed = stats.search.rootFixed.max
        val glue = stats.search.glueClauses.sum
        if (stats.run.backend in NO_CP_DIAGNOSTIC_BACKENDS) {
            if (fixed.isFinite()) ledger.allow(arm, Signal.RootFixings) else ledger.suppress(arm, Signal.RootFixings)
            if (glue > 0.0) ledger.allow(arm, Signal.Glue) else ledger.suppress(arm, Signal.Glue)
        }
        if (fixed > recordRootFixed) {
            ledger.credit(arm, Signal.RootFixings, fixed - recordRootFixed)
            recordRootFixed = fixed
        }
        creditGrowth(ledger, arm, Signal.Glue, glue, glueSeen)
        if (!creditViolation) return
        val violation = stats.ls.incumbentViolation
        if (violation.isNaN() || violation >= recordViolation) return
        if (recordViolation.isFinite()) {
            ledger.credit(arm, Signal.Violation, (recordViolation - violation) / recordViolation)
        }
        recordViolation = violation
    }

    private fun creditGrowth(ledger: RewardLedger, arm: Int, signal: Signal, total: Double, seen: DoubleArray) {
        val grown = total - seen[arm]
        if (grown > 0.0) ledger.credit(arm, signal, grown)
        seen[arm] = total
    }
}

internal class ScheduleLog(private val workers: List<PortfolioWorker>) {
    val progress = PortfolioProgressLog(workers)
    private val segments = LongArray(workers.size)
    private val work = LongArray(workers.size)
    private val millis = LongArray(workers.size)
    private val maxMillis = LongArray(workers.size)
    private val initializationMillis = LongArray(workers.size)
    private val initializationWork = LongArray(workers.size)
    private val initializationCancelled = LongArray(workers.size)
    private val rewards = DoubleArray(workers.size)
    private val failures = LongArray(workers.size)
    private val diagnostics = arrayOfNulls<ArmFailure>(workers.size)
    private val faults = LongArray(workers.size)
    private val reseeds = LongArray(workers.size)

    fun record(arm: Int, spent: Long, elapsed: Long, reward: Double, failed: Boolean) {
        segments[arm]++
        work[arm] += spent
        millis[arm] += elapsed
        maxMillis[arm] = maxOf(maxMillis[arm], elapsed)
        rewards[arm] += reward
        if (failed) failures[arm]++
    }

    @Suppress("TooGenericExceptionCaught")
    fun failure(arm: Int, failure: Throwable, phase: FailurePhase) {
        if (phase == FailurePhase.Close) failures[arm]++
        if (diagnostics[arm] != null) return
        try {
            diagnostics[arm] = ArmFailure(
                workers[arm].armId,
                (failure::class.simpleName ?: "Throwable").take(128),
                failure.message?.take(1024),
                phase.label,
                segments[arm],
                work[arm],
                failure.stackTraceToString().take(4096),
            )
        } catch (reporting: Throwable) {
            failure.suppressSafely(reporting)
            throw failure
        }
    }

    fun initialized(arm: Int, elapsed: Long, work: Long, cancelled: Boolean) {
        initializationMillis[arm] += elapsed
        initializationWork[arm] += work
        if (cancelled) initializationCancelled[arm]++
    }

    fun reseeded(arm: Int) {
        reseeds[arm]++
    }

    // A refuted claim.
    fun fault(arm: Int) {
        faults[arm]++
    }

    // Replicas of one arm share a worker label, so the second and later ones are numbered.
    fun stats(ledger: RewardLedger, proofLedger: RewardLedger = ledger): PortfolioStats {
        val seen = HashMap<String, Int>()
        return PortfolioStats(
            workers.indices.map { arm ->
                val label = workers[arm].label
                val occurrence = (seen[label] ?: 0) + 1
                seen[label] = occurrence
                ArmSchedule(
                    label = if (occurrence == 1) label else "$label#$occurrence",
                    role = workers[arm].role,
                    segments = segments[arm],
                    work = work[arm],
                    millis = millis[arm],
                    maxMillis = maxMillis[arm],
                    initializationMillis = initializationMillis[arm],
                    reseeds = reseeds[arm],
                    initializationWork = initializationWork[arm],
                    initializationCancelled = initializationCancelled[arm],
                    meanReward = if (segments[arm] > 0L) rewards[arm] / segments[arm] else 0.0,
                    failures = failures[arm],
                    failure = diagnostics[arm],
                    faults = faults[arm],
                    credit = (if (workers[arm].auxiliaryProof) proofLedger else ledger).creditOf(arm),
                    sharing = workers[arm].sharingMeter?.snapshot() ?: SharingStats(),
                    phases = progress.phases(arm),
                    lifecycle = progress.lifecycle(arm),
                )
            },
        )
    }
}

internal enum class FailurePhase(val label: String) {
    Opening("opening"),
    Slice("slice"),
    OneShot("one-shot"),
    Close("close"),
}
