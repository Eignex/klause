package com.eignex.klause.presolve

import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveInvocationStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.ceilDivLong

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

    internal class Cooldown(private val tuning: PresolveTuning) {
        private class Visit(val after: Long, val fraction: Double, val cost: Long, val booleans: Int?)

        private val visits = mutableMapOf<PresolvePass, Visit>()

        fun due(pass: PresolvePass, changed: Long, booleans: Int? = null): Boolean {
            val visit = visits[pass] ?: return true
            // A parallel pass may have inspected none of the auxiliaries posted by symmetry breaking.
            if (visit.booleans != booleans) return true
            val delta = changed - visit.after
            return delta > 0 && delta >= visit.fraction && delta >= visit.cost
        }

        fun record(
            pass: PresolvePass,
            outcome: PassOutcome,
            observation: PresolveInvocationStats?,
            share: Long,
            size: Long,
            after: Long,
            booleans: Int? = null,
        ) {
            if (shouldCooldown(pass, outcome, observation, share, tuning.fastPassCooldownDivisor)) {
                val cost = observation?.changeForCost(pass) ?: 0L
                visits[pass] = Visit(after, tuning.rerunChangeFraction * size, cost, booleans)
            } else {
                visits.remove(pass)
            }
        }
    }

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
        val cooldown = Cooldown(tuning)
        val maxPassSliceDivisor = tuning.maxPassSliceDivisor
        val maxNonShrinkingRounds = tuning.maxNonShrinkingRounds
        var version = 0
        val ranAtVersion = HashMap<PresolvePass, Int>()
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
            return cooldown.due(pass, host.changedUnits())
        }

        while (round < maxRounds && !cancellation.presolveStopped()) {
            budget?.recordRound()
            var ranAny = false
            val activeEligible = passes.count { due(it) && host.isEligible(it) }
            val roundBudget = budget?.let {
                roundSliceBudget(it, cancellation, maxRounds - round, passes.size, activeEligible, maxPassSliceDivisor)
            }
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
                cooldown.record(pass, outcome, observation, passShare, size, host.changedUnits())
                host.afterPass(pass)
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

    internal class RoundSliceBudget(
        private val startSpent: Long,
        private val allowance: Long,
        private val fairPassShare: Long,
    ) {
        fun nextShare(budget: PresolveBudget, cancellation: ExecutionControl): Long {
            val roundRemaining = (allowance - (budget.spent() - startSpent)).coerceAtLeast(0L)
            val avail = minOf(remainingBudget(budget, cancellation), roundRemaining)
            return minOf(avail, fairPassShare)
        }
    }

    internal fun roundSliceBudget(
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
