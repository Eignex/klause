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
    private val opposite = BooleanArray(center.size)
    val captured = buildAdjacency(source)

    private fun buildAdjacency(source: SourceProofContext): Boolean {
        val short = mutableListOf<SourceInequality>()
        val activator = hashMapOf<SourceCoordinate, Int>()
        val scanned = source.allPremises { _, premise ->
            if (stop() || !charge(1L, 0L)) return@allPremises false
            val row = premise.inequality
            if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict || row.supportSize !in 2..8) {
                return@allPremises true
            }
            if (!charge(32L * row.supportSize, 96L * row.supportSize)) return@allPremises false
            val terms = row.coefficients
            if (terms.keys.all { it.kind == SourceCoordinate.Kind.Real }) {
                val positive = terms.values.any { it > BigFraction.ZERO }
                if (positive && terms.values.any { it < BigFraction.ZERO }) short += row
                return@allPremises true
            }
            if (terms.size != 2 || !row.rhs.isZero) return@allPremises true
            val real = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real }
                ?: return@allPremises true
            val integer = terms.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer }
                ?: return@allPremises true
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO && integer.key.id in center.indices) {
                activator.getOrPut(real.key) { integer.key.id }
            }
            true
        }
        if (!scanned) return false
        for (row in short) {
            if (stop() || !charge(128L * row.supportSize, 96L * row.supportSize)) return false
            val linked = IntArray(row.supportSize)
            var linkedCount = 0
            var hasActive = false
            var hasInactive = false
            row.forEachCoefficient { coordinate, _ ->
                activator[coordinate]?.let {
                    linked[linkedCount++] = it
                    if (center[it]) hasActive = true else hasInactive = true
                }
                true
            }
            if (hasActive && hasInactive) {
                for (i in 0 until linkedCount) opposite[linked[i]] = true
            }
        }
        return true
    }

    fun connectsOppositeCapacity(id: Int): Boolean = id in opposite.indices && opposite[id]
}
