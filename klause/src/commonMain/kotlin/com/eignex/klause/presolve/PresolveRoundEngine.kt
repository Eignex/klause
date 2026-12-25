package com.eignex.klause.presolve

import com.eignex.klause.solution.Sample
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
        val defaultPassBaseWorkWeight = tuning.defaultPassBaseWorkWeight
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
            var eligible = passes.count(::due)
            for (pass in passes) {
                if (cancellation.presolveStopped()) break
                if (!due(pass)) continue
                ranAtVersion[pass] = version
                ranAny = true
                val slice = budget?.let { sliceOf(it, cancellation, eligible, maxPassSliceDivisor) }
                eligible--
                val size = host.modelSize()
                budget?.recordPass(pass)
                val before = budget?.lastInvocation
                when (host.runPass(pass, slice)) {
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
                if (pass.timing != PresolveTiming.FAST) {
                    unitsAfterRun[pass] = host.changedUnits()
                    sizeAtRun[pass] = size
                    val observation = budget?.lastInvocation?.takeIf { it !== before && it.pass == pass.id }
                    changeForCost[pass] = observation?.changeForCost(pass, defaultPassBaseWorkWeight) ?: 0L
                }
                host.afterPass(pass)
            }
            if (infeasible) break
            if (!ranAny) break
            round++
            val roundEndComplexity = host.complexity()
            val reduced = roundStartComplexity - roundEndComplexity
            if (reduced > 0 && reduced.toDouble() < abortFraction * roundStartComplexity) break
            roundStartComplexity = roundEndComplexity
        }
        return Result(fired.toList(), infeasible)
    }

    // Reverse application order.
    fun compose(reconstructs: List<(Sample) -> Sample>): (Sample) -> Sample = if (reconstructs.isEmpty()) {
        { it }
    } else {
        { sample -> reconstructs.foldRight(sample) { f, acc -> f(acc) } }
    }

    private fun sliceOf(
        budget: PresolveBudget,
        cancellation: ExecutionControl,
        eligible: Int,
        maxPassSliceDivisor: Int,
    ): ExecutionControl {
        val budgetLeft = budget.remaining()
        val quotaLeft = cancellation.admission?.takeIf { it.quotaOwner === budget }?.quotaRemaining
        val left = if (quotaLeft != null) minOf(budgetLeft, quotaLeft) else budgetLeft
        val share = if (eligible > 1) left / minOf(eligible, maxPassSliceDivisor) else left
        return budget.slice(share) or cancellation
    }
}

private fun PresolveInvocationStats.changeForCost(
    pass: PresolvePass,
    defaultPassBaseWorkWeight: Long,
): Long {
    val removedOccurrences = input.occurrences?.let { before -> output.occurrences?.let { before - it } } ?: 0L
    // Added factors and replaced rows alone do not establish useful yield. Tightening and net
    // representation reductions are proxies; neither promises better propagation or learning.
    val yield = maxOf(
        1L, removedOccurrences, (input.factors - output.factors).toLong(),
        narrowedColumns.toLong(), fixedColumns.toLong(),
    )
    // Self-metered passes charge visits directly; other passes normalize by their entry weight.
    // Ceiling divisions avoid overflow and make a costly empty or interrupted call require more change.
    val entries = ceilDivLong(work, pass.baseWorkWeight(defaultPassBaseWorkWeight).coerceAtLeast(1L))
    return ceilDivLong(entries, yield)
}
