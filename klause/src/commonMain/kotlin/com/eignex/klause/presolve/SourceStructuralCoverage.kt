package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.runtime.identityHash

// Coverage of the completed structural miss applies to retained occurrences over the same domains.
internal class SourceStructuralCoverage(private val source: Problem, private val preserveStructure: Boolean) {
    class Selection(val denseRows: IntArray?)

    fun select(input: BakedProblem, keepStructure: Boolean, token: ExecutionControl): Selection? {
        if (preserveStructure != keepStructure || source.numIntVars != input.numIntVars ||
            source.numRealVars != input.numRealVars || source.numBoolVars != input.numBoolVars ||
            source.semantics !== input.semantics || source.settings !== input.settings
        ) return Selection(null)
        return PresolveScan(token).use { scan -> selectWithin(input, scan) }
    }

    private fun selectWithin(input: BakedProblem, scan: PresolveScan): Selection? {
        val sourceFactors = source.factors
        val inputFactors = input.factors
        if (inputFactors.isEmpty()) return Selection(intArrayOf())
        if (scan.poll()) return null
        if (scan.admission?.quotaAvailable?.let { input.numIntVars.toLong() >= it } == true) return Selection(null)
        val sameDomains = ByteArray(input.numIntVars)
        scan.charge(input.numIntVars.toLong())
        val ranges = ColumnRanges.of(source.declaredIntDomains)
        val rows = IntArrayList(0)
        var remaining: MutableMap<Occurrence, Int>? = null
        for (index in inputFactors.indices) {
            if (!visit(scan)) return null
            val factor = inputFactors[index]
            if (remaining == null && sourceFactors.getOrNull(index) !== factor) {
                remaining = countRemaining(sourceFactors, index, scan) ?: return null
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
                if (!visit(scan)) return null
                if (sameDomains[v] == 0.toByte()) {
                    val root = input.rootIntDomain(v)
                    val declared = source.intDomainOrNull(v)
                    val same = ranges.isClosed(v) && root.min == ranges.min(v) && root.max == ranges.max(v) &&
                        (declared === root || (root.holeCount == 0L && (declared?.holeCount ?: 0L) == 0L))
                    sameDomains[v] = if (same) 1 else -1
                }
                if (sameDomains[v] < 0) {
                    rows.add(index)
                    break
                }
            }
        }
        if (scan()) return null
        return if (rows.size == inputFactors.size) Selection(null) else Selection(rows.toIntArray())
    }

    private fun countRemaining(factors: Array<Factor>, start: Int, scan: PresolveScan): MutableMap<Occurrence, Int>? {
        val counts = HashMap<Occurrence, Int>()
        for (index in start until factors.size) {
            if (!visit(scan)) return null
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

    private fun visit(scan: PresolveScan): Boolean {
        if (scan.poll()) return false
        scan.charge(1L)
        return true
    }
}
