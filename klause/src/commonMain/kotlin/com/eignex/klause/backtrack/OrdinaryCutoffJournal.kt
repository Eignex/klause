package com.eignex.klause.backtrack

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.BigFraction

internal class OrdinaryCutoffJournal(private val emit: (String) -> Unit = ::println) {
    private data class Samples(val counts: IntArray = IntArray(4), val scopes: MutableSet<String> = HashSet())

    private val cutoffs = LinkedHashMap<Long, Samples>()

    fun observe(
        cutoff: Double, external: Double, effective: Double, local: Double, depth: Int, pruned: Boolean,
        prefix: () -> List<SearchDecision>,
    ) {
        if (!cutoff.isFinite() || depth !in 0..80) return
        val bits = cutoff.toBits()
        val samples = cutoffs[bits] ?: run {
            if (cutoffs.size == 6) return
            Samples().also { cutoffs[bits] = it }
        }
        val band = when (depth) {
            0 -> 0
            in 1..4 -> 1
            in 5..12 -> 2
            else -> 3
        }
        if (samples.counts[band] >= LIMITS[band]) return
        val path = prefix()
        if (path.size != depth) return
        val bounds = ArrayList<String>(depth)
        for (decision in path) {
            bounds += when (decision) {
                is SearchDecision.IntAtMost -> "${decision.variable}:u:${decision.upper}"
                is SearchDecision.IntAtLeast -> "${decision.variable}:l:${decision.lower}"
                is SearchDecision.IntEqual -> "${decision.variable}:e:${decision.value}"
                else -> return
            }
        }
        val condition = bounds.distinct().sorted().joinToString(",").ifEmpty { "root" }
        if (!samples.scopes.add(condition)) return
        val exact = checkNotNull(BigFraction.ofDouble(cutoff))
        samples.counts[band]++
        emit("FINITE_CUT_ORDINARY_CUTOFF worker=bt/lp-default bits=$bits cutoff=$exact " +
            "externalBits=${external.toBits()} effectiveBits=${effective.toBits()} localBits=${local.toBits()} " +
            "depth=$depth nativePruned=$pruned condition=$condition")
    }

    private companion object {
        val LIMITS = intArrayOf(1, 4, 6, 12)
    }
}
