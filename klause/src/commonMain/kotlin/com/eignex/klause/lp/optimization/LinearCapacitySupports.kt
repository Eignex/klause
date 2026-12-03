package com.eignex.klause.lp.optimization

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class LinearCapacitySupports private constructor(
    source: SourceProofContext,
    private val columns: Int,
    private val center: BooleanArray?,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Boolean,
    private val shareTopology: Boolean,
) {
    constructor(source: SourceProofContext, center: BooleanArray, stop: ExecutionControl,
        charge: (Long, Long) -> Boolean, shareTopology: Boolean = false,
    ) : this(source, center.size, center, stop, charge, shareTopology)

    private val opposite = center?.let { BooleanArray(columns) }
    private var topologyInput: Pair<List<SourceInequality>, Map<SourceCoordinate, Int>>? = null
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
            if (real.value > BigFraction.ZERO && integer.value < BigFraction.ZERO &&
                integer.key.id in 0 until columns
            ) {
                activator.getOrPut(real.key) { integer.key.id }
            }
            true
        }
        if (!scanned) return false
        if (center != null && !markOpposite(short, activator, center, requireNotNull(opposite))) return false
        if (shareTopology) topologyInput = short to activator
        return true
    }

    private fun markOpposite(short: List<SourceInequality>, activator: Map<SourceCoordinate, Int>, center: BooleanArray,
        opposite: BooleanArray): Boolean {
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

    fun captureTopology(): LinearCapacityTopology? {
        val (rows, activator) = topologyInput ?: return null
        topologyInput = null
        val words = (columns + Long.SIZE_BITS - 1) / Long.SIZE_BITS
        val count = columns * words
        val work = 1L + count + rows.sumOf { 4L * it.supportSize * it.supportSize }
        if (stop() || !charge(work, 192L + 8L * count)) return null
        val links = LongArray(count)
        val members = IntArray(8)
        var hasLinks = false
        for (row in rows) {
            if (stop()) return null
            var size = 0
            row.forEachCoefficient { coordinate, _ ->
                activator[coordinate]?.let { members[size++] = it }
                true
            }
            for (i in 0 until size) {
                for (j in 0 until size) {
                    if (members[i] == members[j]) continue
                    val target = members[j]
                    val word = members[i] * words + target / Long.SIZE_BITS
                    links[word] = links[word] or (1L shl (target % Long.SIZE_BITS))
                    hasLinks = true
                }
            }
        }
        return LinearCapacityTopology(words, links, hasLinks)
    }

    fun connectsOppositeCapacity(id: Int): Boolean = opposite?.getOrNull(id) == true

    companion object {
        fun captureTopology(source: SourceProofContext, columns: Int, stop: ExecutionControl,
            charge: (Long, Long) -> Boolean): LinearCapacityTopology? =
            LinearCapacitySupports(source, columns, null, stop, charge, shareTopology = true).captureTopology()
    }
}

internal class LinearCapacityTopology(private val words: Int, private val links: LongArray, val hasLinks: Boolean) {
    fun forEachLinked(id: Int, visit: (Int) -> Unit) {
        for (word in 0 until words) {
            var remaining = links[id * words + word]
            while (remaining != 0L) {
                visit(word * Long.SIZE_BITS + remaining.countTrailingZeroBits())
                remaining = remaining and (remaining - 1)
            }
        }
    }
}
