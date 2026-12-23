package com.eignex.klause.factor.global

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.global.internals.proposeRandomSwaps
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

internal class SortInvariant(private val xs: IntArray, private val ys: IntArray) : RescoredInvariant() {

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val xsVals = LongArray(xs.size) { state.assignment.intValue(xs[it]) }
        val ysVals = LongArray(ys.size) { state.assignment.intValue(ys[it]) }
        val sortedXs = xsVals.copyOf().also { it.sort() }
        for (i in ys.indices) {
            val target = sortedXs[i]
            if (target != ysVals[i] && target in state.rootDomains[ys[i]]) {
                sink.addChannelingIntSet(state, ys[i], target)
            }
        }
        val xsCount = MutableLongIntMap().also { for (v in xsVals) it.addTo(v, 1) }
        val ysCount = MutableLongIntMap().also { for (v in ysVals) it.addTo(v, 1) }
        val over = LongArrayList()
        val under = LongArrayList()
        xsCount.forEach { v, c -> if (c > ysCount.getOrDefault(v, 0)) over.add(v) }
        ysCount.forEach { v, c -> if (c > xsCount.getOrDefault(v, 0)) under.add(v) }
        for (oi in 0 until over.size) {
            val v = over[oi]
            for (ui in 0 until under.size) {
                val vPrime = under[ui]
                for (k in xs.indices) {
                    if (xsVals[k] == v && vPrime in state.rootDomains[xs[k]]) {
                        sink.addChannelingIntSet(state, xs[k], vPrime)
                        break
                    }
                }
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) =
        proposeRandomSwaps(state, xs, sink, GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) { _, _ -> true }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        val sortedXs = LongArray(xs.size) { state.assignment.intValue(xs[it]) }.also { it.sort() }
        for (i in ys.indices) {
            val target = sortedXs[i]
            if (target !in state.rootDomains[ys[i]]) return false
            if (state.assumptions.isFrozenInt(ys[i]) && state.assignment.intValue(ys[i]) != target) return false
        }
        for (i in ys.indices) {
            if (!state.assumptions.isFrozenInt(ys[i])) state.assignment.setInt(ys[i], sortedXs[i])
        }
        return true
    }

    // The positions of `ys` that differ from sorted `xs`.
    override fun score(state: LocalSearchState, changed: Int, value: Long): Int {
        val xsVals = LongArray(xs.size) { i -> if (xs[i] == changed) value else state.assignment.intValue(xs[i]) }
            .also { it.sort() }
        val ysVals = LongArray(ys.size) { i -> if (ys[i] == changed) value else state.assignment.intValue(ys[i]) }
        var m = 0
        for (i in ysVals.indices) if (ysVals[i] != xsVals[i]) m++
        return compressViolation(m.toLong(), state.violationSoftCap)
    }
}
