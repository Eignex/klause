package com.eignex.klause.backtrack

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.BigFraction

internal class OrdinaryCutoffJournal(
    private val emit: (String) -> Unit = ::println,
) {
    private data class Entry(
        val depth: Int, val condition: String, val cutoff: BigFraction, val lower: BigFraction, val operandBits: Long,
    ) {
        val margin = cutoff - lower
    }

    private val candidates = Array(LIMITS.size) { ArrayList<Entry>() }
    private var comparisons = 0L
    private var open = 0L
    private var scopeCandidates = 0L
    private var stalls = 0
    private var lowerDeclines = 0
    private val routes = linkedMapOf<String, Long>()

    fun route(stage: String) {
        routes[stage] = (routes[stage] ?: 0L) + 1L
    }

    fun observe(
        operand: Double, lower: BigFraction, cutoff: BigFraction, depth: Int, pruned: Boolean,
        prefix: () -> List<SearchDecision>,
    ) {
        comparisons++
        if (pruned || lower >= cutoff) return
        open++
        val band = when (depth) {
            0 -> 0
            in 1..12 -> 1
            in 13..32 -> 2
            in 33..80 -> 3
            else -> return
        }
        val bucket = candidates[band]
        val replace = if (bucket.size >= LIMITS[band]) bucket.indices.maxWith { left, right ->
            bucket[left].margin.compareTo(bucket[right].margin)
        } else -1
        if (replace >= 0 && cutoff - lower >= bucket[replace].margin) return
        val condition = condition(depth, prefix()) ?: return
        if (bucket.any { it.condition == condition && it.cutoff == cutoff }) return
        scopeCandidates++
        val entry = Entry(depth, condition, cutoff, lower, operand.toBits())
        if (replace < 0) bucket += entry else bucket[replace] = entry
    }

    fun observeStall(
        stall: LpEngine.CutoffStall, depth: Int, pruned: Boolean, prefix: () -> List<SearchDecision>,
    ) {
        val event = if (stall.missingLower) {
            if (lowerDeclines++ >= 128) return
            "LOWER_DECLINE"
        } else {
            if (stalls++ >= 12) return
            "STALL"
        }
        val scope = condition(depth, prefix()) ?: "unsupported"
        emit("FINITE_CUT_ORDINARY_THRESHOLD_$event cutoff=${stall.cutoff} termination=${stall.termination} " +
            "pivots=${stall.pivots} work=${stall.work} pruned=$pruned depth=$depth condition=$scope")
    }

    private fun condition(depth: Int, path: List<SearchDecision>): String? {
        if (path.size != depth) return null
        val bounds = ArrayList<String>(depth)
        for (decision in path) {
            bounds += when (decision) {
                is SearchDecision.IntAtMost -> "${decision.variable}:u:${decision.upper}"
                is SearchDecision.IntAtLeast -> "${decision.variable}:l:${decision.lower}"
                is SearchDecision.IntEqual -> "${decision.variable}:e:${decision.value}"
                else -> return null
            }
        }
        return bounds.distinct().sorted().joinToString(",").ifEmpty { "root" }
    }

    fun finish() {
        val ranked = candidates.flatMap { it }.sortedWith { left, right -> left.margin.compareTo(right.margin) }
        emit("FINITE_CUT_ORDINARY_THRESHOLD_COUNTS comparisons=$comparisons open=$open " +
            "retainedCandidates=$scopeCandidates stored=${ranked.size}")
        emit("FINITE_CUT_ORDINARY_THRESHOLD_ROUTES " +
            routes.entries.sortedBy { it.key }.joinToString(" ") { "${it.key}=${it.value}" })
        for (entry in ranked) {
            emit("FINITE_CUT_ORDINARY_THRESHOLD worker=bt/lp-default cutoff=${entry.cutoff} " +
                "lower=${entry.lower} margin=${entry.margin} operandBits=${entry.operandBits} " +
                "depth=${entry.depth} condition=${entry.condition}")
        }
    }

    private companion object {
        val LIMITS = intArrayOf(4, 10, 12, 22)
    }
}
