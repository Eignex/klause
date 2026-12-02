package com.eignex.klause.bench.profile

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class SourceCapacityExchanges(
    source: SourceProofContext,
    private val center: String,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Boolean,
) {
    private val adjacent = Array(center.length) { linkedSetOf<Int>() }

    init {
        buildAdjacency(source)
    }

    private fun buildAdjacency(source: SourceProofContext) {
        val short = mutableListOf<SourceInequality>()
        val activator = hashMapOf<SourceCoordinate, Int>()
        for (premise in source.premises.values) {
            if (stop()) return
            val row = premise.inequality
            val terms = row.coefficients
            if (premise.guards.isNotEmpty() || premise.integerPins.isNotEmpty() || row.strict ||
                terms.size !in 2..8) continue
            if (!charge(32L * terms.size, 96L * terms.size)) return
            if (terms.keys.all { it.kind == SourceCoordinate.Kind.Real }) {
                if (terms.values.any { it > BigFraction.ZERO } && terms.values.any { it < BigFraction.ZERO }) short += row
                continue
            }
            if (terms.size != 2 || !row.rhs.isZero) continue
            val real = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
            val integer = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO && integer.key.id in center.indices) {
                activator.putIfAbsent(real.key, integer.key.id)
            }
        }
        for (row in short) {
            val coordinates = row.coefficients.keys
            if (stop() || !charge(128L * coordinates.size, 96L * coordinates.size)) return
            val linked = coordinates.mapNotNull(activator::get).distinct()
            for (id in linked) adjacent[id].addAll(linked.filter { it != id })
        }
    }

    fun nearbyOpenings(root: Int): List<Int> {
        if (stop() || !charge(64L * center.length, 32L * center.length)) return emptyList()
        val direct = adjacent[root]
        val second = direct.flatMap { adjacent[it] }.distinct().filter { it !in direct }
        return (direct.sorted() + second.sorted()).filter { center[it] == '0' }.take(3)
    }
}
