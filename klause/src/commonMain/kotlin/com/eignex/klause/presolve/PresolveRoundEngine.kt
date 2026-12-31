package com.eignex.klause.presolve

import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveInvocationStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ceilDivLong

internal enum class PassOutcome {
    UNCHANGED,

    // A sound cheap applicability check excluded the pass.
    SKIPPED,

    // Analysis stopped without a completed reduction.
    INTERRUPTED,

    // The slice could not pay to start the pass.
    UNFUNDED,

    CHANGED,

    INFEASIBLE,
}

// Bounded-fixpoint scheduler shared by the source and finite presolve lanes.
internal object PresolveRoundEngine {

    // A host owns its lane's model and change types, so the source lane runs over declarations and the
    // finite lane over root domains under one schedule.
    interface RoundHost {
        // `slice` caps this pass's share of the phase budget; null leaves the host's cancellation in place.
        fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome

        val window: PassWindow? get() = null

        // Invoked whether or not the pass fired.
        fun afterPass(pass: PresolvePass) {}

        // Read at round boundaries for the abort check.
        fun complexity(): Long

        // Factors plus columns, the scale `changedUnits` is weighed against.
        fun modelSize(): Long

        // Factors dropped or added plus columns narrowed, cumulative.
        fun changedUnits(): Long

        // Null parks the pass permanently.
        fun inputRevision(pass: PresolvePass): Long? = null

        // Cheap applicability check used only to count passes sharing a round's budget slice.
        fun isEligible(pass: PresolvePass): Boolean = true
    }

    class Result(val fired: List<PresolvePass>, val infeasible: Boolean)

    // Any change re-enables every `PresolveTiming.FAST` pass. A costlier pass runs again only once the
    // other passes have changed at least `rerunChangeFraction` of the model it last ran over and met its
    // observed work per useful reduction. These are spending heuristics, not search-cost bounds.
    fun run(
        passes: List<PresolvePass>,
        maxRounds: Int,
        cancellation: ExecutionControl,
        budget: PresolveBudget?,
        host: RoundHost,
        abortFraction: Double = 0.001,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): Result {
        val rerunChangeFraction = tuning.rerunChangeFraction
        val maxPassSliceDivisor = tuning.maxPassSliceDivisor
        val maxNonShrinkingRounds = tuning.maxNonShrinkingRounds
        val fastPassCooldownDivisor = tuning.fastPassCooldownDivisor
        var version = 0
        val ranAtVersion = HashMap<PresolvePass, Int>()
        // The host's change counter just after an expensive pass last ran, so its own change never counts
        // toward re-running it, and the model size it ran over.
        val unitsAfterRun = HashMap<PresolvePass, Long>()
        val sizeAtRun = HashMap<PresolvePass, Long>()
        val changeForCost = HashMap<PresolvePass, Long>()
        val fired = LinkedHashSet<PresolvePass>()
        val exhausted = HashMap<PresolvePass, Long?>()
        var infeasible = false
        var round = 0
        var roundStartComplexity = host.complexity()
        var nonShrinkingRounds = 0

        fun due(pass: PresolvePass): Boolean {
            if (ranAtVersion[pass] == version) return false
            if (pass in exhausted) {
                val revision = host.inputRevision(pass)
                if (revision == null || revision == exhausted[pass]) return false
                exhausted.remove(pass)
            }
            val after = unitsAfterRun[pass] ?: return true
            val changedSince = host.changedUnits() - after
            return changedSince > 0 && changedSince >= rerunChangeFraction * sizeAtRun.getValue(pass) &&
                changedSince >= changeForCost.getValue(pass)
        }

        while (round < maxRounds && !cancellation.presolveStopped()) {
            budget?.recordRound()
            var ranAny = false
            val window = host.window
            val scheduled = window?.let { passes.filterTo(mutableSetOf()) { due(it) && host.isEligible(it) } }
            window?.due = scheduled
            val activeEligible = scheduled?.size ?: passes.count { due(it) && host.isEligible(it) }
            val roundBudget = budget?.let {
                roundSliceBudget(it, cancellation, maxRounds - round, passes.size, activeEligible, maxPassSliceDivisor)
            }
            try {
                for (pass in passes) {
                    if (cancellation.presolveStopped()) break
                    if (!due(pass)) continue
                    ranAtVersion[pass] = version
                    ranAny = true
                    val passShare = roundBudget?.nextShare(budget, cancellation) ?: 0L
                    val slice = budget?.let { it.slice(passShare) or cancellation }
                    val size = host.modelSize()
                    budget?.recordPass(pass)
                    val before = budget?.lastInvocation
                    if (window != null && roundBudget != null) {
                        window.available = roundBudget.remaining(budget, cancellation)
                    }
                    val outcome = host.runPass(pass, slice)
                    when (outcome) {
                        PassOutcome.INFEASIBLE -> {
                            fired.add(pass)
                            infeasible = true
                        }

                        PassOutcome.CHANGED -> {
                            fired.add(pass)
                            version++
                        }

                        PassOutcome.UNCHANGED -> if (pass.skipAfterEmpty) exhausted[pass] = host.inputRevision(pass)
                        PassOutcome.SKIPPED, PassOutcome.INTERRUPTED, -> Unit
                        PassOutcome.UNFUNDED -> continue
                    }
                    if (infeasible) break
                    val observation = budget?.lastInvocation?.takeIf { it !== before && it.pass == pass.id }
                    if (shouldCooldown(pass, outcome, observation, passShare, fastPassCooldownDivisor)) {
                        unitsAfterRun[pass] = host.changedUnits()
                        sizeAtRun[pass] = size
                        changeForCost[pass] = observation?.changeForCost(pass) ?: 0L
                    } else {
                        unitsAfterRun.remove(pass)
                        sizeAtRun.remove(pass)
                        changeForCost.remove(pass)
                    }
                    host.afterPass(pass)
                }
            } finally {
                window?.finish()
            }
            if (infeasible || !ranAny) break
            round++
            val roundEndComplexity = host.complexity()
            val reduced = roundStartComplexity - roundEndComplexity
            if (reduced > 0) {
                nonShrinkingRounds = 0
                if (abortFraction > 0.0 && reduced.toDouble() < abortFraction * roundStartComplexity) break
            } else if (abortFraction > 0.0 && roundStartComplexity > 0L) {
                nonShrinkingRounds++
                if (nonShrinkingRounds >= maxNonShrinkingRounds) break
            }
            roundStartComplexity = roundEndComplexity
        }
        return Result(fired.toList(), infeasible)
    }

    private class RoundSliceBudget(
        private val startSpent: Long,
        private val allowance: Long,
        private val fairPassShare: Long,
    ) {
        fun remaining(budget: PresolveBudget, cancellation: ExecutionControl): Long {
            val roundRemaining = (allowance - (budget.spent() - startSpent)).coerceAtLeast(0L)
            return minOf(remainingBudget(budget, cancellation), roundRemaining)
        }

        fun nextShare(budget: PresolveBudget, cancellation: ExecutionControl): Long =
            minOf(remaining(budget, cancellation), fairPassShare)
    }

    private fun roundSliceBudget(
        budget: PresolveBudget,
        cancellation: ExecutionControl,
        roundsRemaining: Int,
        totalPasses: Int,
        activeEligible: Int,
        maxPassSliceDivisor: Int,
    ): RoundSliceBudget {
        val left = remainingBudget(budget, cancellation)
        val roundDivisor = if (roundsRemaining > 1 && totalPasses > 1) {
            minOf(roundsRemaining, maxPassSliceDivisor)
        } else {
            1
        }
        val allowance = if (left <= 0L) 0L else maxOf(1L, left / roundDivisor)
        val passDivisor = if (activeEligible > 1) maxOf(activeEligible, maxPassSliceDivisor) else 1
        val fairPassShare = if (allowance <= 0L) 0L else maxOf(1L, allowance / passDivisor)
        return RoundSliceBudget(budget.spent(), allowance, fairPassShare)
    }

    private fun shouldCooldown(
        pass: PresolvePass,
        outcome: PassOutcome,
        observation: PresolveInvocationStats?,
        passShare: Long,
        fastPassCooldownDivisor: Int,
    ): Boolean {
        if (pass.timing != PresolveTiming.FAST) return true
        return outcome == PassOutcome.INTERRUPTED ||
            observation?.outcome == PresolveInvocationOutcome.INTERRUPTED ||
            (outcome != PassOutcome.CHANGED && observation != null &&
                passShare > 0L && observation.work >= passShare / fastPassCooldownDivisor)
    }

    private fun remainingBudget(budget: PresolveBudget, cancellation: ExecutionControl): Long {
        val budgetLeft = budget.remaining()
        val quotaLeft = cancellation.admission?.takeIf { it.quotaOwner === budget }?.quotaRemaining
        return if (quotaLeft != null) minOf(budgetLeft, quotaLeft) else budgetLeft
    }
}

private fun PresolveInvocationStats.changeForCost(pass: PresolvePass): Long {
    val removedOccurrences = input.occurrences?.let { before -> output.occurrences?.let { before - it } } ?: 0L
    // Added factors and replaced rows alone do not establish useful yield. Tightening and net
    // representation reductions are proxies; neither promises better propagation or learning.
    val yield = maxOf(
        1L, removedOccurrences, (input.factors - output.factors).toLong(),
        narrowedColumns.toLong(), fixedColumns.toLong(),
    )
    // Self-metered passes charge visits directly; other passes normalize by their entry weight.
    // Ceiling divisions avoid overflow and make a costly empty or interrupted call require more change.
    val entries = ceilDivLong(work, pass.baseWorkWeight().coerceAtLeast(1L))
    return ceilDivLong(entries, yield)
}
