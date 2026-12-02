package com.eignex.klause.lp.optimization

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class LinearCapacitySupports(
    source: SourceProofContext,
    private val columns: Int,
    stop: ExecutionControl,
    charge: (Long, Long) -> Boolean,
) {
    private val words = (columns + Long.SIZE_BITS - 1) / Long.SIZE_BITS
    private val neighbors = LongArray(columns * words)
    val captured = buildAdjacency(source, stop, charge)

    private fun buildAdjacency(
        source: SourceProofContext,
        stop: ExecutionControl,
        charge: (Long, Long) -> Boolean,
    ): Boolean {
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
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO && integer.key.id in 0 until columns) {
                activator.getOrPut(real.key) { integer.key.id }
            }
            true
        }
        if (!scanned) return false
        val linked = IntArray(8)
        for (row in short) {
            if (stop() || !charge(128L * row.supportSize, 96L * row.supportSize)) return false
            var linkedCount = 0
            row.forEachCoefficient { coordinate, _ ->
                activator[coordinate]?.let { linked[linkedCount++] = it }
                true
            }
            for (i in 0 until linkedCount) {
                for (j in i + 1 until linkedCount) {
                    if (linked[i] != linked[j]) {
                        connect(linked[i], linked[j])
                        connect(linked[j], linked[i])
                    }
                }
            }
        }
        return true
    }

    private fun connect(left: Int, right: Int) {
        val word = left * words + right / Long.SIZE_BITS
        neighbors[word] = neighbors[word] or (1L shl (right % Long.SIZE_BITS))
    }

    fun hasLinkedCapacity(id: Int): Boolean = (0 until words).any { neighbors[id * words + it] != 0L }

    fun firstLinkedCapacity(id: Int, accepts: (Int) -> Boolean): Int? {
        for (word in 0 until words) {
            var remaining = neighbors[id * words + word]
            while (remaining != 0L) {
                val linked = word * Long.SIZE_BITS + remaining.countTrailingZeroBits()
                if (accepts(linked)) return linked
                remaining = remaining and (remaining - 1)
            }
        }
        return null
    }
}
