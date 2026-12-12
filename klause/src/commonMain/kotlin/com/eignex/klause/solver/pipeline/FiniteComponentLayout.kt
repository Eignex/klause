package com.eignex.klause.solver.pipeline

import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.fitsPresolveEntry
import com.eignex.klause.presolve.observe
import com.eignex.klause.presolve.presolveSize
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet

internal class FiniteComponentLayout private constructor(
    val problem: BakedProblem,
    val blocks: List<IntArrayList>,
    val fixedBools: ByteArray,
    val hasActiveBooleans: Boolean,
    val remainingWork: Long,
) {
    companion object {
        internal const val UNFIXED: Byte = 0
        internal const val FIXED_TRUE: Byte = 1
        private const val FIXED_FALSE: Byte = -1

        fun admit(
            problem: BakedProblem,
            budget: PresolveBudget,
            work: Long,
            cancellation: ExecutionControl,
        ): FiniteComponentLayout? {
            if (work <= 0L || cancellation()) return null
            val token = budget.slice(work) or cancellation
            return budget.observe("independent-component-layout", PresolveLane.FINITE, { problem.presolveSize() }, null) {
                observation ->
                val partition = partition(problem, token) ?: return@observe null
                observation?.structuralImpact = mapOf("blocks" to partition.blocks.size.toLong(),
                    "dominantBlock" to if (partition.dominant) 1L else 0L)
                val remaining = token.admission?.quotaAvailable ?: 0L
                if (partition.blocks.size < 2 || partition.dominant || remaining <= 0L) {
                    observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    return@observe null
                }
                observation?.outcome = PresolveInvocationOutcome.COMPLETE
                FiniteComponentLayout(problem, partition.blocks, partition.fixedBools,
                    partition.hasActiveBooleans, remaining)
            }
        }

        private class Partition(
            val blocks: List<IntArrayList>,
            val fixedBools: ByteArray,
            val dominant: Boolean,
            val hasActiveBooleans: Boolean,
        )

        private fun partition(problem: BakedProblem, token: ExecutionControl): Partition? {
            val boolCount = problem.numBoolVars
            val width = boolCount.toLong() + problem.numIntVars
            val work = 2L * width + 2L * problem.numFactors + 2L * boolCount
            if (!token.fitsPresolveEntry(work)) return null
            token.charge(work)
            if (token()) return null
            val fixedBools = ByteArray(boolCount)
            (problem.rootDeductions as? PropagationResult.Implied)?.forEachBool { id, value ->
                fixedBools[id] = if (value) FIXED_TRUE else FIXED_FALSE
            }
            val connected = IntDisjointSet(width.toInt())
            val anchors = IntArray(problem.numFactors) { -1 }
            var hasActiveBooleans = false
            for ((index, factor) in problem.factors.withIndex()) {
                val ints = factor.intVars
                val bools = factor.boolVars
                token.charge(1L + 2L * (ints.size.toLong() + bools.size))
                if (token()) return null
                var anchor = -1
                for (column in bools) {
                    if (fixedBools[column] != UNFIXED) continue
                    hasActiveBooleans = true
                    if (anchor < 0) anchor = column else connected.union(anchor, column)
                }
                for (column in ints) {
                    if (problem.rootIntDomain(column).isFixed) continue
                    val slot = boolCount + column
                    if (anchor < 0) anchor = slot else connected.union(anchor, slot)
                }
                anchors[index] = anchor
            }
            val factors = LinkedHashMap<Int, IntArrayList>()
            var activeFactors = 0
            for ((index, anchor) in anchors.withIndex()) {
                if (token()) return null
                if (anchor >= 0) {
                    factors.getOrPut(connected.find(anchor)) { IntArrayList() }.add(index)
                    activeFactors++
                }
            }
            val largest = factors.entries.firstOrNull { it.value.size > activeFactors / 2 }
            val dominant = if (factors.size < 2 || largest == null) false else {
                hasColumnMajority(largest.key, connected, factors, width.toInt(), token) ?: return null
            }
            return Partition(factors.values.toList(), fixedBools, dominant, hasActiveBooleans)
        }

        private fun hasColumnMajority(
            root: Int,
            connected: IntDisjointSet,
            factors: Map<Int, IntArrayList>,
            width: Int,
            token: ExecutionControl,
        ): Boolean? {
            val work = 2L * width
            if (!token.fitsPresolveEntry(work)) return null
            token.charge(work)
            var active = 0
            var owned = 0
            for (column in 0 until width) {
                if (token()) return null
                val owner = connected.find(column)
                if (owner !in factors) continue
                active++
                if (owner == root) owned++
            }
            return owned > active / 2
        }
    }
}
