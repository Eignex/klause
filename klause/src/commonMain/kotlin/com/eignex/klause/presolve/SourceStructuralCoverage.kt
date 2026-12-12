package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.runtime.identityHash

// Coverage of the completed structural miss applies to retained occurrences over the same domains.
internal class SourceStructuralCoverage(private val source: Problem, private val preserveStructure: Boolean) {
    class Selection(val denseRows: IntArray?)

    fun select(input: BakedProblem, keepStructure: Boolean, token: ExecutionControl): Selection? {
        if (preserveStructure != keepStructure || source.numIntVars != input.numIntVars ||
            source.numRealVars != input.numRealVars || source.numBoolVars != input.numBoolVars ||
            source.semantics !== input.semantics || source.settings !== input.settings
        ) return Selection(null)
        return PresolveScan(token).use { scan ->
            // Leave most of the live slice for the rule in case the overlap is small.
            val work = minOf(3L * input.numFactors, (scan.admission?.quotaAvailable ?: Long.MAX_VALUE) / 4L)
            selectWithin(input, CoverageScan(scan, work))
        }
    }

    private fun selectWithin(input: BakedProblem, scan: CoverageScan): Selection? {
        val sourceFactors = source.factors
        val inputFactors = input.factors
        if (inputFactors.isEmpty()) return Selection(intArrayOf())
        val sameDomains = MutableIntIntMap()
        val ranges = ColumnRanges.of(source.declaredIntDomains)
        val rows = IntArrayList(0)
        var remaining: MutableMap<Occurrence, Int>? = null
        for (index in inputFactors.indices) {
            if (!scan.visit()) return scan.fallback()
            val factor = inputFactors[index]
            if (remaining == null && sourceFactors.getOrNull(index) !== factor) {
                remaining = countRemaining(sourceFactors, index, scan) ?: return scan.fallback()
            }
            if (factor is Clause) continue
            if (remaining != null) {
                val key = Occurrence(factor)
                val count = remaining[key] ?: 0
                if (count == 0) {
                    rows.add(index)
                    continue
                }
                if (count == 1) remaining.remove(key) else remaining[key] = count - 1
            }
            for (v in factor.intVars) {
                if (!scan.visit()) return scan.fallback()
                var relation = sameDomains.getOrDefault(v, 0)
                if (relation == 0) {
                    val root = input.rootIntDomain(v)
                    val declared = source.intDomainOrNull(v)
                    val same = ranges.isClosed(v) && root.min == ranges.min(v) && root.max == ranges.max(v) &&
                        (declared === root || (root.holeCount == 0L && (declared?.holeCount ?: 0L) == 0L))
                    relation = if (same) 1 else -1
                    sameDomains.put(v, relation)
                }
                if (relation < 0) {
                    rows.add(index)
                    break
                }
            }
        }
        if (scan.stopped()) return null
        return if (rows.size == inputFactors.size) Selection(null) else Selection(rows.toIntArray())
    }

    private fun countRemaining(factors: Array<Factor>, start: Int, scan: CoverageScan): MutableMap<Occurrence, Int>? {
        if (factors.size - start > scan.left) return null
        val counts = HashMap<Occurrence, Int>()
        for (index in start until factors.size) {
            if (!scan.visit()) return null
            val factor = factors[index]
            if (factor is Clause) continue
            val key = Occurrence(factor)
            counts[key] = (counts[key] ?: 0) + 1
        }
        return counts
    }

    private class Occurrence(private val factor: Factor) {
        override fun equals(other: Any?): Boolean = other is Occurrence && factor === other.factor
        override fun hashCode(): Int = identityHash(factor)
    }

    private class CoverageScan(private val scan: PresolveScan, var left: Long) {
        fun visit(): Boolean {
            if (left == 0L || scan.poll()) return false
            left--
            scan.charge(1L)
            return true
        }

        fun stopped(): Boolean = scan()

        fun fallback(): Selection? = if (scan.stopped) null else Selection(null)
    }
}
