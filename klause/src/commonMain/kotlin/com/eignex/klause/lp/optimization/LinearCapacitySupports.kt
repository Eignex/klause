package com.eignex.klause.lp.optimization

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class LinearCapacitySupports(
    source: SourceProofContext,
    private val center: BooleanArray,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Boolean,
) {
    private val adjacent = Array(center.size) { linkedSetOf<Int>() }
    val captured = buildAdjacency(source)

    private fun buildAdjacency(source: SourceProofContext): Boolean {
        val short = mutableListOf<SourceInequality>()
        val activator = hashMapOf<SourceCoordinate, Int>()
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
            if (terms.size != 2 || !row.rhs.isZero) continue
            val real = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
            val integer = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO && integer.key.id in center.indices) {
                activator.getOrPut(real.key) { integer.key.id }
            }
        }
        for (row in short) {
            val coordinates = row.coefficients.keys
            if (stop() || !charge(128L * coordinates.size, 96L * coordinates.size)) return false
            val linked = coordinates.mapNotNull(activator::get).distinct()
            for (id in linked) adjacent[id].addAll(linked.filter { it != id })
        }
        return true
    }

    fun connectsOppositeCapacity(id: Int): Boolean = id in center.indices &&
        adjacent[id].any { center[it] != center[id] }
}
