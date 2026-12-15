package com.eignex.klause.presolve

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.PresolveInvocationStats
import com.eignex.klause.util.ExecutionControl

// Share of the model that other passes must change before a pass above [PresolveTiming.FAST] runs again,
// in addition to its observed cost/yield threshold.
private const val RERUN_CHANGE_FRACTION = 0.01
private const val SYMMETRY_WORK_GRANT = 32_000_000L
private const val SYMMETRY_RETAINED_REDUCTION_CREDIT = 8_000_000L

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
        // [slice] caps this pass's share of the phase budget; null leaves the host's cancellation in place.
        fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome

        // Invoked whether or not the pass fired.
        fun afterPass(pass: PresolvePass) {}

        // Read at round boundaries for the abort check.
        fun complexity(): Long

        // Factors plus columns, the scale [changedUnits] is weighed against.
        fun modelSize(): Long

        // Factors dropped or added plus columns narrowed, cumulative.
        fun changedUnits(): Long

        // Null parks the pass permanently.
        fun inputRevision(pass: PresolvePass): Long? = null
    }

    class Result(val fired: List<PresolvePass>, val infeasible: Boolean)

    // Any change re-enables every [PresolveTiming.FAST] pass. A costlier pass runs again only once the
    // other passes have changed at least `RERUN_CHANGE_FRACTION` of the model it last ran over and met its
    // observed work per useful reduction. These are spending heuristics, not search-cost bounds.
    fun run(
        passes: List<PresolvePass>,
        maxRounds: Int,
        cancellation: ExecutionControl,
        budget: PresolveBudget?,
        host: RoundHost,
        abortFraction: Double = 0.001,
        overrides: Map<PresolvePass, Boolean> = emptyMap(),
    ): Result {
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
        val fundedSymmetry = PresolvePass.BREAK_SYMMETRIES.takeIf { budget != null && overrides[it] != true }
        var symmetryCredit = SYMMETRY_WORK_GRANT

        fun due(pass: PresolvePass): Boolean {
            if (ranAtVersion[pass] == version) return false
            if (pass == fundedSymmetry && symmetryCredit == 0L) return false
            if (pass in exhausted) {
                val revision = host.inputRevision(pass)
                if (revision == null || revision == exhausted[pass]) return false
                exhausted.remove(pass)
            }
            val after = unitsAfterRun[pass] ?: return true
            val changedSince = host.changedUnits() - after
            return changedSince > 0 && changedSince >= RERUN_CHANGE_FRACTION * sizeAtRun.getValue(pass) &&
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
                val funded = pass == fundedSymmetry
                val slice = budget?.let {
                    sliceOf(it, cancellation, eligible, if (funded) symmetryCredit else Long.MAX_VALUE)
                }
                eligible--
                val size = host.modelSize()
                budget?.recordPass(pass)
                val before = budget?.lastInvocation
                val spentBefore = if (funded) budget?.spent() ?: 0L else 0L
                val outcome = host.runPass(pass, slice)
                if (funded && budget != null) {
                    val retained = budget.lastInvocation?.takeIf {
                        it !== before && it.pass == pass.id && outcome == PassOutcome.CHANGED
                    }
                    val left = (symmetryCredit - (budget.spent() - spentBefore)).coerceAtLeast(0L)
                    symmetryCredit = minOf(SYMMETRY_WORK_GRANT, left + (retained?.symmetryCredit() ?: 0L))
                }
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
                if (pass.timing != PresolveTiming.FAST) {
                    unitsAfterRun[pass] = host.changedUnits()
                    sizeAtRun[pass] = size
                    val observation = budget?.lastInvocation?.takeIf { it !== before && it.pass == pass.id }
                    changeForCost[pass] = observation?.changeForCost(pass) ?: 0L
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
        workLimit: Long,
    ): ExecutionControl {
        val left = budget.remaining()
        val share = if (eligible > 1) left / 2 else left
        return budget.slice(minOf(share, workLimit)) or cancellation
    }
}

private fun PresolveInvocationStats.symmetryCredit(): Long =
    // A fixed column can also be counted as narrowed or appear as an added unit.
    maxOf(output.factors - input.factors, narrowedColumns, fixedColumns).toLong() *
        SYMMETRY_RETAINED_REDUCTION_CREDIT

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
    val entries = work.ceilDiv(pass.baseWorkWeight.coerceAtLeast(1L))
    return entries.ceilDiv(yield)
}

private fun Long.ceilDiv(divisor: Long): Long = this / divisor + if (this % divisor == 0L) 0L else 1L
