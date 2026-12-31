package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.internals.MDD_PATH_WEIGHT_MAX_CELLS
import com.eignex.klause.factor.table.internals.MDD_PATH_WEIGHT_MAX_EDGES
import com.eignex.klause.factor.table.internals.MDD_PATH_WEIGHT_MAX_STATES
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet

internal class MddPathWeights private constructor(
    private val mdd: Mdd,
    private val index: MddTransitionIndex,
) {
    private val prefix = Array(mdd.numStatesPerLayer.size) { IntArray(mdd.numStatesPerLayer[it]) }
    private val suffix = Array(mdd.numStatesPerLayer.size) { IntArray(mdd.numStatesPerLayer[it]) }
    private var domains: Array<IntDomain>? = null
    private var complete = false

    fun supportCounts(
        state: PropagationState,
        position: Int,
        values: LongArray,
        visit: () -> Boolean,
    ): ExtensionalSupportCounts? {
        var unchanged = domains != null
        for (i in mdd.seq.indices) {
            if (!visit()) return null
            if (domains?.get(i) !== state.intDomains[mdd.seq[i]]) unchanged = false
        }
        if (!unchanged) {
            complete = false
            domains = null
            if (!rebuild(state, visit)) return null
        }
        if (!complete) return null
        val counts = IntArray(values.size)
        val head = index.fwdHead[position]
        val pointers = index.fwdPtr[position]
        val domain = state.intDomains[mdd.seq[position]]
        for (src in prefix[position].indices) {
            if (!visit()) return null
            if (prefix[position][src] == 0) continue
            for (edge in head[src] until head[src + 1]) {
                if (!visit()) return null
                val p = pointers[edge]
                val sym = mdd.transitions[p + 1]
                val dst = mdd.transitions[p + 2].toInt()
                if (sym !in domain || dst !in suffix[position + 1].indices) continue
                val candidate = values.binarySearchLong(sym)
                if (candidate >= 0) {
                    // Each term and each marginal is bounded by the admitted root path count.
                    counts[candidate] += (prefix[position][src].toLong() * suffix[position + 1][dst]).toInt()
                }
            }
        }
        val total = suffix[0][mdd.initial]
        return if (total == 0) null else ExtensionalSupportCounts(counts, total)
    }

    private fun rebuild(state: PropagationState, visit: () -> Boolean): Boolean {
        for (layer in mdd.numStatesPerLayer.indices) {
            for (s in 0 until mdd.numStatesPerLayer[layer]) {
                if (!visit()) return false
                prefix[layer][s] = 0
                suffix[layer][s] = 0
            }
        }
        for (s in mdd.accepting) {
            if (!visit()) return false
            if (s in suffix.last().indices) suffix.last()[s] = 1
        }
        for (layer in mdd.seq.lastIndex downTo 0) {
            val domain = state.intDomains[mdd.seq[layer]]
            for (p in index.fwdPtr[layer]) {
                if (!visit()) return false
                val src = mdd.transitions[p].toInt()
                val dst = mdd.transitions[p + 2].toInt()
                if (mdd.transitions[p + 1] !in domain || dst !in suffix[layer + 1].indices) continue
                val sum = suffix[layer][src].toLong() + suffix[layer + 1][dst]
                if (sum > Int.MAX_VALUE) return decline(state)
                suffix[layer][src] = sum.toInt()
            }
        }
        prefix[0][mdd.initial] = 1
        for (layer in mdd.seq.indices) {
            val domain = state.intDomains[mdd.seq[layer]]
            for (p in index.fwdPtr[layer]) {
                if (!visit()) return false
                val src = mdd.transitions[p].toInt()
                val dst = mdd.transitions[p + 2].toInt()
                if (mdd.transitions[p + 1] !in domain || dst !in suffix[layer + 1].indices ||
                    suffix[layer + 1][dst] == 0
                ) continue
                val sum = prefix[layer + 1][dst].toLong() + prefix[layer][src]
                if (sum > Int.MAX_VALUE) return decline(state)
                prefix[layer + 1][dst] = sum.toInt()
            }
        }
        domains = Array(mdd.seq.size) { state.intDomains[mdd.seq[it]] }
        complete = true
        return true
    }

    private fun decline(state: PropagationState): Boolean {
        domains = Array(mdd.seq.size) { state.intDomains[mdd.seq[it]] }
        return false
    }

    companion object {
        fun build(
            state: PropagationState,
            mdd: Mdd,
            index: MddTransitionIndex,
            visit: () -> Boolean,
        ): MddPathWeights? {
            if (index.hasIntervals || mdd.seq.size > MDD_PATH_WEIGHT_MAX_STATES) return null
            if (mdd.initial !in 0 until mdd.numStatesPerLayer[0]) return null
            var states = 0
            var edges = 0
            for (layer in mdd.numStatesPerLayer.indices) {
                if (!visit() || mdd.numStatesPerLayer[layer] > MDD_PATH_WEIGHT_MAX_STATES - states) return null
                states += mdd.numStatesPerLayer[layer]
                if (layer < mdd.seq.size) {
                    val count = index.fwdPtr[layer].size
                    if (count > MDD_PATH_WEIGHT_MAX_EDGES - edges) return null
                    edges += count
                }
            }
            val cells = states * 2 + mdd.seq.size * 2
            if (cells > MDD_PATH_WEIGHT_MAX_CELLS - state.mddPathWeightCells) return null
            val variables = IntHashSet()
            for (v in mdd.seq) {
                if (!visit() || !variables.add(v)) return null
            }
            for (layer in mdd.seq.indices) {
                val head = index.fwdHead[layer]
                val pointers = index.fwdPtr[layer]
                for (src in 0 until mdd.numStatesPerLayer[layer]) {
                    if (!visit()) return null
                    val symbols = LongHashSet()
                    for (edge in head[src] until head[src + 1]) {
                        if (!visit()) return null
                        val p = pointers[edge]
                        if (!symbols.add(mdd.transitions[p + 1])) return null
                    }
                }
            }
            state.mddPathWeightCells += cells
            return MddPathWeights(mdd, index)
        }
    }
}
