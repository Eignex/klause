package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.LinearCapacityTopology
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class JointCapacityPoseRank(
    val scope: SourceProofContext,
    val coordinates: List<SourceCoordinate>,
    val poses: List<Int>,
) {
    companion object {
        private data class Exchange(val closing: Int, val opening: Int, val saving: BigFraction)

        fun prepare(source: SourceProofContext, center: Sample, supports: LinearCapacityTopology,
            budget: SourceLpBudget, stop: ExecutionControl, onDecline: (String) -> Unit): JointCapacityPoseRank? {
            fun decline(reason: String): JointCapacityPoseRank? {
                onDecline(reason)
                return null
            }
            val funding = budget.funding ?: return decline("MissingFunding")
            val columns = center.numIntVars
            if (columns !in 2..96 || source.premiseCount > 4096) return decline("ScopeSize")
            if (stop()) return decline("Cancellation")
            val work = 1L + 16L * source.premiseCount + 8L * columns * columns
            val bytes = 4096L + 128L * source.premiseCount + 32L * columns * columns
            if (funding.availableWork <= work || !funding.reserveAllocation(bytes)) return decline("Funding")
            budget.observe(preparation = work)
            val costs = activationCosts(source, onDecline) ?: return null
            val active = BooleanArray(columns) { center.exactIntValue(it).signum() != 0 }
            val exchanges = mutableListOf<Exchange>()
            for (closing in 0 until columns) {
                if (stop()) return decline("Cancellation")
                val saved = costs[closing] ?: continue
                if (!active[closing]) continue
                supports.forEachLinked(closing) { opening ->
                    val cost = costs[opening] ?: BigFraction.ZERO
                    if (!active[opening] && saved > cost) exchanges += Exchange(closing, opening, saved - cost)
                }
            }
            val ranked = exchanges.sortedWith { a, b -> b.saving.compareTo(a.saving) }.take(8)
            if (ranked.isEmpty()) return decline("NoSaving")
            val ids = ranked.flatMap { listOf(it.closing, it.opening) }.distinct().sorted()
            val choices = ranked.map { it.opening }.distinct()
            val positions = ids.withIndex().associate { it.value to it.index }
            val scored = linkedMapOf<Int, BigFraction>()
            val original = source.scope.condition
            val lower = original.lower.toMutableMap()
            val upper = original.upper.toMutableMap()
            for (id in 0 until columns) {
                if (stop()) return decline("Cancellation")
                if (id in positions) continue
                val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, id)
                val value = if (active[id]) BigFraction.ONE else BigFraction.ZERO
                if (lower[coordinate]?.let { value < it } == true || upper[coordinate]?.let { value > it } == true) {
                    return decline("CenterPins")
                }
                lower[coordinate] = value
                upper[coordinate] = value
            }
            val centerMask = ids.withIndex().fold(0) { mask, (bit, id) ->
                if (active[id]) mask or (1 shl bit) else mask
            }
            fun offer(closing: List<Int>, opening: List<Int>) {
                val opened = opening.distinct()
                val saving = closing.fold(BigFraction.ZERO) { total, id -> total + costs.getValue(id) } -
                    opened.fold(BigFraction.ZERO) { total, id -> total + (costs[id] ?: BigFraction.ZERO) }
                if (saving <= BigFraction.ZERO) return
                val mask = (closing + opened).fold(centerMask) { bits, id -> bits xor (1 shl positions.getValue(id)) }
                scored[mask] = saving
            }
            for ((i, first) in ranked.withIndex()) {
                if (stop()) return decline("Cancellation")
                offer(listOf(first.closing), listOf(first.opening))
                for (j in i + 1 until ranked.size) {
                    val second = ranked[j]
                    if (first.closing == second.closing) continue
                    val closing = listOf(first.closing, second.closing)
                    val opening = listOf(first.opening, second.opening)
                    offer(closing, opening)
                    for (extra in choices) offer(closing, opening + extra)
                }
            }
            val scope = source.atScope(source.scope.copy(condition = original.copy(lower = lower, upper = upper)))
            return JointCapacityPoseRank(scope, ids.map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) },
                scored.entries.sortedWith { a, b -> b.value.compareTo(a.value) }.map { it.key })
        }

        private fun activationCosts(source: SourceProofContext, onDecline: (String) -> Unit): Map<Int, BigFraction>? {
            fun decline(reason: String): Map<Int, BigFraction>? {
                onDecline(reason)
                return null
            }
            val objective = source.objective.entries.singleOrNull() ?: return decline("ObjectiveTermCount")
            if (objective.key.kind != SourceCoordinate.Kind.Real || objective.value <= BigFraction.ZERO) {
                return decline("ObjectiveCoordinate")
            }
            val candidates = source.premises.values.filter { premise ->
                premise.guardCount == 0 && premise.integerPinCount == 0 && !premise.inequality.strict &&
                    premise.inequality.coefficient(objective.key) != null
            }.map { it.inequality }
            val row = candidates.singleOrNull {
                it.coefficient(objective.key)?.let { value -> value < BigFraction.ZERO } == true
            } ?: return decline("ObjectiveLowerRow")
            val opposite = candidates.singleOrNull {
                it.coefficient(objective.key)?.let { value -> value > BigFraction.ZERO } == true
            } ?: return decline("ObjectiveUpperRow")
            if (row.supportSize != opposite.supportSize || row.rhs != opposite.rhs.negated() ||
                row.coefficients.any { (id, value) -> opposite.coefficient(id) != value.negated() }
            ) return decline("ObjectiveEquality")
            return row.coefficients.entries.filter { it.key.kind == SourceCoordinate.Kind.Integer }
                .associate { it.key.id to it.value }
        }
    }
}
