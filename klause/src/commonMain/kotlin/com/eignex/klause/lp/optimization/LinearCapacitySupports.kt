package com.eignex.klause.lp.optimization

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

internal class LinearCapacitySupports(
    private val source: SourceProofContext,
    private val center: BooleanArray,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Boolean,
    includeAffineSwitches: Boolean = false,
) {
    private val adjacent = Array(center.size) { linkedSetOf<Int>() }
    private val activator = hashMapOf<SourceCoordinate, Int>()
    val captured = buildAdjacency(source, includeAffineSwitches)

    private fun buildAdjacency(source: SourceProofContext, includeAffineSwitches: Boolean): Boolean {
        val short = mutableListOf<SourceInequality>()
        val switches = if (includeAffineSwitches) hashMapOf<SourceCoordinate, MutableSet<Int>>() else null
        for (premise in source.premises.values) {
            if (stop()) return false
            val row = premise.inequality
            val terms = row.coefficients
            if (premise.guards.isNotEmpty() || premise.integerPins.isNotEmpty() || row.strict ||
                terms.size !in 2..8) continue
            if (!charge(32L * terms.size, 96L * terms.size)) return false
            if (terms.keys.all { it.kind == SourceCoordinate.Kind.Real }) {
                val positive = terms.values.any { it > BigFraction.ZERO }
                if (positive && terms.values.any { it < BigFraction.ZERO }) short += row
                continue
            }
            if (switches != null && terms.size <= 4) {
                val control = terms.keys.singleOrNull { it.kind == SourceCoordinate.Kind.Integer }
                if (control != null && control.id in center.indices &&
                    terms.keys.all { it == control || it.kind == SourceCoordinate.Kind.Real }
                ) {
                    if (!charge(32L * terms.size, 96L * terms.size)) return false
                    for (coordinate in terms.keys) {
                        if (coordinate != control) switches.getOrPut(coordinate) { linkedSetOf() }.add(control.id)
                    }
                }
            }
            if (terms.size != 2 || !row.rhs.isZero) continue
            val real = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
            val integer = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO && integer.key.id in center.indices) {
                activator.getOrPut(real.key) { integer.key.id }
            }
        }
        for (linked in switches?.values.orEmpty()) {
            if (stop() || !charge(16L * linked.size * linked.size, 64L * linked.size)) return false
            for (id in linked) adjacent[id].addAll(linked.filter { it != id })
        }
        for (row in short) {
            val coordinates = row.coefficients.keys
            if (stop() || !charge(128L * coordinates.size, 96L * coordinates.size)) return false
            val linked = if (switches == null) coordinates.mapNotNull(activator::get).distinct()
            else coordinates.flatMap { switches[it].orEmpty() + listOfNotNull(activator[it]) }.distinct()
            for (id in linked) adjacent[id].addAll(linked.filter { it != id })
        }
        return true
    }

    fun canExchange(): Boolean = center.indices.any { id ->
        center[id] && adjacent[id].any { !center[it] }
    }

    fun fixedActivators(): Set<Int> {
        val lower = mutableMapOf<SourceCoordinate, BigFraction>()
        val upper = mutableMapOf<SourceCoordinate, BigFraction>()
        repeat(3) {
            val previousLower = lower.toMap()
            val previousUpper = upper.toMap()
            for (premise in source.premises.values) {
                if (stop()) return emptySet()
                val row = premise.inequality
                val terms = row.coefficients
                if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
                    terms.size !in 1..16) continue
                if (!charge(12L * (terms.size + 1) * (terms.size + 1), 32L * (terms.size + 1))) return emptySet()
                val minimum = terms.mapValues { (id, value) ->
                    val bound = if (value > BigFraction.ZERO) previousLower[id] else previousUpper[id]
                    bound?.let { value * it }
                }
                val missing = minimum.count { it.value == null }
                if (missing > 1) continue
                val total = minimum.values.filterNotNull().fold(BigFraction.ZERO) { sum, value -> sum + value }
                for ((id, value) in terms) {
                    val contribution = minimum[id]
                    if (missing == 1 && contribution != null) continue
                    val bound = (row.rhs - total + (contribution ?: BigFraction.ZERO)) * value.reciprocal()
                    if (value > BigFraction.ZERO) {
                        if (upper[id]?.let { it <= bound } != true) upper[id] = bound
                    } else if (lower[id]?.let { it >= bound } != true) lower[id] = bound
                }
            }
        }
        return activator.entries.mapNotNullTo(mutableSetOf()) { (real, id) ->
            id.takeIf { lower[real]?.let { it > BigFraction.ZERO } == true }
        }
    }

    fun nearbyOpenings(root: Int): List<Int> {
        if (stop() || !charge(64L * center.size, 32L * center.size)) return emptyList()
        val direct = adjacent[root]
        val second = direct.flatMap { adjacent[it] }.distinct().filter { it !in direct }
        return (direct.sorted() + second.sorted()).filter { !center[it] }.take(3)
    }
}
