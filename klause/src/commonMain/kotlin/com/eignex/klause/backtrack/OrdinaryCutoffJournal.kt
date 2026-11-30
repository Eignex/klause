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

    private data class Query(
        val depth: Int, val prefix: List<SearchDecision>, val route: String, val cutoff: BigFraction?, val pruned: Boolean,
    )

    private class IncumbentRead(val incumbent: Double, val operand: Double) {
        var firstNode: Query? = null
        var firstAdmission: Query? = null
    }

    private data class StalledQuery(val stall: LpEngine.CutoffStall, val query: Query)

    private val candidates = Array(LIMITS.size) { ArrayList<Entry>() }
    private val incumbentReads = ArrayList<IncumbentRead>()
    private val stalledQueries = ArrayList<StalledQuery>()
    private var bestExternalRead = Double.POSITIVE_INFINITY
    private var comparisons = 0L
    private var open = 0L
    private var scopeCandidates = 0L
    private var stalls = 0
    private var lowerDeclines = 0
    private val routes = linkedMapOf<String, Long>()

    fun route(stage: String) {
        routes[stage] = (routes[stage] ?: 0L) + 1L
    }

    fun externalRead(incumbent: Double) {
        if (incumbent.isFinite() && incumbent < bestExternalRead) bestExternalRead = incumbent
    }

    fun beginNode(incumbent: Double, operand: Double): Boolean {
        if (!incumbent.isFinite() || !operand.isFinite()) return false
        val previous = incumbentReads.lastOrNull()
        if (previous == null || incumbent < previous.incumbent) {
            incumbentReads += IncumbentRead(incumbent, operand)
            stalls = 0
            lowerDeclines = 0
            return true
        }
        return incumbent == previous.incumbent && previous.firstAdmission == null
    }

    fun finishNode(
        admitted: Boolean, route: String, cutoff: BigFraction?, depth: Int, pruned: Boolean,
        prefix: () -> List<SearchDecision>,
    ) {
        val read = checkNotNull(incumbentReads.lastOrNull())
        if (read.firstNode != null && !admitted) return
        val query = Query(depth, prefix(), route, cutoff, pruned)
        if (read.firstNode == null) read.firstNode = query
        if (admitted) read.firstAdmission = query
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
            else -> 3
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
        if (stall.missingLower) {
            if (lowerDeclines++ >= 128) return
        } else {
            if (stalls++ >= 12) return
        }
        val route = if (stall.missingLower) "LOWER_DECLINE" else "STALL"
        stalledQueries += StalledQuery(stall, Query(depth, prefix(), route, stall.cutoff, pruned))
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
        emit("FINITE_CUT_ORDINARY_READS effective=${incumbentReads.size} bestExternal=$bestExternalRead " +
            "bestExternalBits=${bestExternalRead.toBits()}")
        for ((index, read) in incumbentReads.withIndex()) {
            fun report(label: String, query: Query?) {
                if (query == null) return
                val scope = condition(query.depth, query.prefix) ?: "unsupported"
                emit("FINITE_CUT_ORDINARY_$label read=${index + 1} incumbent=${read.incumbent} " +
                    "incumbentBits=${read.incumbent.toBits()} operandBits=${read.operand.toBits()} " +
                    "cutoff=${query.cutoff} route=${query.route} pruned=${query.pruned} " +
                    "depth=${query.depth} condition=$scope")
            }
            report("FIRST_NODE", read.firstNode)
            report("FIRST_LP", read.firstAdmission)
        }
        for ((stall, query) in stalledQueries) {
            val scope = condition(query.depth, query.prefix) ?: "unsupported"
            emit("FINITE_CUT_ORDINARY_THRESHOLD_${query.route} cutoff=${query.cutoff} termination=${stall.termination} " +
                "pivots=${stall.pivots} work=${stall.work} pruned=${query.pruned} depth=${query.depth} condition=$scope")
        }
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
