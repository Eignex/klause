package com.eignex.klause.localsearch

import com.eignex.klause.solution.Move
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList

private val EMPTY_INTS = emptyIntArray()

// Directed ejection chain after F. Glover, "Ejection chains, reference structures and alternating path methods
// for traveling salesman problems", Discrete Applied Mathematics 65, 1996,
// https://doi.org/10.1016/0166-218X(94)00037-E.
// Each step repairs the factor the previous step newly regressed, so the coordinated shape follows what actually
// breaks. Touched variables stay pinned, so a chain never undoes itself; the state is reverted exactly and the best
// prefix of at least two parts is returned. It is returned even above the start cost so the score race arbitrates;
// keeping only improving walks starves the pool where coordinated escapes are needed. Single-part walks are already
// in the repair pool.
internal fun LocalSearchState.buildRepairChain(first: Move, maxDepth: Int, propose: MoveSink): List<Move>? {
    val startCost = cost
    val oldStep = tabu.step
    val parts = ArrayList<Move>(maxDepth + 1)
    val inverses = ArrayList<Move>(maxDepth + 1)
    val savedSlots = IntArrayList(maxDepth + 1)
    val savedTouched = LongArrayList(maxDepth + 1)
    val savedCounts = IntArrayList(maxDepth + 1)
    val pinnedSlots = IntHashSet()
    // Degree of every potentially-affected factor at its first sighting — the chain-start
    // baseline that "newly regressed" is measured against.
    val baseDegree = repairChainDegrees.also { it.clear() }

    fun applyPart(p: Move) {
        val slot = slotOf(p)
        if (pinnedSlots.add(slot)) {
            savedSlots.add(slot)
            savedTouched.add(tabu.lastTouched[slot])
            savedCounts.add(tabu.touchCount[slot])
        }
        recordBaseDegrees(p, baseDegree)
        inverses.add(inverseOf(p))
        apply(p)
        parts.add(p)
    }

    // Best (minimum-cost, ties to shorter) ≥2-part prefix seen during the walk — the
    // candidate actually emitted, so a walk that peaks early and then degrades still
    // contributes its good prefix.
    var bestPrefixLen = 0
    var bestPrefixCost = Long.MAX_VALUE
    var next: Move? = first
    var depth = 0
    try {
        while (next != null) {
            next.forEachPart { applyPart(it) }
            depth++
            if (parts.size >= 2 && cost < bestPrefixCost) {
                bestPrefixCost = cost
                bestPrefixLen = parts.size
            }
            if (cost < startCost || depth >= maxDepth) break
            val target = baseDegree.worstRegressed(factorDegree, weights.factorWeights)
            next = if (target < 0) null else pickChainRepair(target, pinnedSlots, propose)
        }
        return if (bestPrefixLen >= 2) parts.subList(0, bestPrefixLen) else null
    } finally {
        for (i in inverses.indices.reversed()) apply(inverses[i])
        tabu.step = oldStep
        for (i in 0 until savedSlots.size) {
            tabu.lastTouched[savedSlots[i]] = savedTouched[i]
            tabu.touchCount[savedSlots[i]] = savedCounts[i]
        }
    }
}

// Keeps each factor's first sighting, the chain-start baseline.
private fun LocalSearchState.recordBaseDegrees(p: Move, base: RepairChainDegrees) {
    fun record(occurrences: IntArray) {
        for (fid in occurrences) base.record(fid, factorDegree[fid])
    }
    when (p) {
        is Move.BoolFlip -> record(projection.boolOccurrences[p.varId])
        is Move.IntSet -> record(projection.intOccurrences[p.varId])
        is Move.RealSet -> return record(projection.realOccurrences[p.varId])
        is Move.Compound -> error("Compound parts must be primitive")
    }
    val net = invariants ?: return
    val ints = if (p is Move.IntSet) intArrayOf(p.varId) else EMPTY_INTS
    val bools = if (p is Move.BoolFlip) intArrayOf(p.varId) else EMPTY_INTS
    for (idx in net.affectedNodes(ints, bools)) {
        val n = net.node(idx)
        record(if (n.outIsBool) projection.boolOccurrences[n.out] else projection.intOccurrences[n.out])
    }
}

// Ties are broken uniformly; null ends the chain.
internal fun LocalSearchState.pickChainRepair(target: Int, pinnedSlots: IntHashSet, propose: MoveSink): Move? {
    propose.clear()
    factors[target].proposeRepairMoves(this, target, propose)
    var best: Move? = null
    var bestDelta = Long.MAX_VALUE
    var ties = 0
    outer@ for (i in 0 until propose.size) {
        val m = propose.moveAt(i)
        m.forEachPart { if (slotOf(it) in pinnedSlots) continue@outer }
        val d = if (m is Move.BoolFlip && repairChainClauseOnly && invariants?.readsBool(m.varId) != true) {
            boolBreakCount[m.varId].toLong() - boolMakeCount[m.varId]
        } else {
            netDelta(m)
        }
        if (d < bestDelta) {
            best = m
            bestDelta = d
            ties = 1
        } else if (d == bestDelta) {
            ties++
            if (rng.nextInt(ties) == 0) best = m
        }
    }
    return best
}
