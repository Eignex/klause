package com.eignex.klause.backtrack

import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class OrdinarySourceCutoff(val bound: BigFraction, val condition: SourceCondition,
    val families: Set<CutFamily> = emptySet(),
) {
    val familyNames: String get() = families.map { it.name }.sorted().joinToString(",")

    fun matches(threshold: BigFraction, prefix: List<SearchDecision>, stop: ExecutionControl): Boolean {
        if (threshold > bound || stop()) return false
        val live = ordinaryCutoffCondition(prefix, stop) ?: return false
        return matches(threshold, live) && !stop()
    }

    fun matches(threshold: BigFraction, live: SourceCondition): Boolean = threshold <= bound && live.implies(condition)
}

internal fun ordinaryCutoffCondition(prefix: List<SearchDecision>, stop: ExecutionControl): SourceCondition? {
    var live = SourceCondition()
    fun integer(id: Int) = SourceCoordinate(SourceCoordinate.Kind.Integer, id)
    for (decision in prefix) {
        if (stop()) return null
        live = when (decision) {
            is SearchDecision.IntAtMost -> live.bound(integer(decision.variable),
                BigFraction.ofLong(decision.upper), upper = true)
            is SearchDecision.IntAtLeast -> live.bound(integer(decision.variable),
                BigFraction.ofLong(decision.lower), upper = false)
            is SearchDecision.IntEqual -> live.bound(integer(decision.variable),
                BigFraction.ofLong(decision.value), upper = false)
                .bound(integer(decision.variable), BigFraction.ofLong(decision.value), upper = true)
            else -> return null
        }
    }
    return live
}

internal class OrdinaryCutoffJournal(
    private val emit: (String) -> Unit = ::println,
    private val excludedActivity: Int? = null,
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
    private val routes = linkedMapOf<String, Long>()

    fun route(stage: String) {
        routes[stage] = (routes[stage] ?: 0L) + 1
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
        val path = prefix()
        if (path.size != depth) return
        val bounds = ArrayList<String>(depth)
        for (decision in path) {
            bounds += when (decision) {
                is SearchDecision.IntAtMost -> {
                    if (decision.variable == excludedActivity && decision.upper <= 0L) return
                    "${decision.variable}:u:${decision.upper}"
                }
                is SearchDecision.IntAtLeast -> {
                    if (decision.variable == excludedActivity && decision.lower >= 1L) return
                    "${decision.variable}:l:${decision.lower}"
                }
                is SearchDecision.IntEqual -> {
                    if (decision.variable == excludedActivity) return
                    "${decision.variable}:e:${decision.value}"
                }
                else -> return
            }
        }
        val condition = bounds.distinct().sorted().joinToString(",").ifEmpty { "root" }
        if (bucket.any { it.condition == condition && it.cutoff == cutoff }) return
        scopeCandidates++
        val entry = Entry(depth, condition, cutoff, lower, operand.toBits())
        if (replace < 0) bucket += entry else bucket[replace] = entry
    }

    fun finish() {
        val ranked = candidates.flatMap { it }.sortedWith { left, right -> left.margin.compareTo(right.margin) }
        emit("FINITE_CUT_ORDINARY_THRESHOLD_COUNTS comparisons=$comparisons open=$open " +
            "retainedCandidates=$scopeCandidates stored=${ranked.size}")
        val routeCounts = routes.toSortedMap().entries.joinToString(" ") { "${it.key}=${it.value}" }
        emit("FINITE_CUT_ORDINARY_THRESHOLD_ROUTES $routeCounts")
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
