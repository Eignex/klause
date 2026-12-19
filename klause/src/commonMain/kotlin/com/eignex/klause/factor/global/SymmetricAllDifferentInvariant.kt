package com.eignex.klause.factor.global

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.InvariantNetwork
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntArrayList

internal class SymmetricAllDifferentInvariant(private val xs: IntArray, indexOffset: Int) : Invariant {

    private val indexRange = indexOffset.toLong()..(indexOffset.toLong() + xs.lastIndex)

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        brokenPositions(state, ov = -1, nv = 0L) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(brokenPositions(state, ov = -1, nv = 0L).toLong(), state.violationSoftCap)

    internal fun blocksSingleIntChange(net: InvariantNetwork?): Boolean =
        xs.size >= 2 && (net == null || xs.none { net.isDefinedInt(it) })

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val after = brokenPositions(state, ov = intVar, nv = newValue)
        return compressViolation(after.toLong(), state.violationSoftCap) -
            compressViolation(brokenPositions(state, ov = -1, nv = 0L).toLong(), state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int = 0

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        for (i in xs.indices) {
            val v = state.assignment.intValue(xs[i])
            val want = indexRange.first + i
            if (v !in indexRange) {
                val di = state.rootDomains[xs[i]]
                if (want in di) sink.addChannelingIntSet(state, xs[i], want)
                continue
            }
            val target = xs[(v - indexRange.first).toInt()]
            val backVal = state.assignment.intValue(target)
            if (backVal != want) {
                if (want in state.rootDomains[target]) {
                    sink.addChannelingIntSet(state, target, want)
                }
                val xiDom = state.rootDomains[xs[i]]
                if (backVal in indexRange && backVal in xiDom && backVal != v) {
                    sink.addChannelingIntSet(state, xs[i], backVal)
                }
                if (want in xiDom && want != v) sink.addChannelingIntSet(state, xs[i], want)
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val n = xs.size
        if (n < 2) return
        val fixed = IntArrayList()
        for (i in 0 until n) {
            if (state.assignment.intValue(xs[i]) == indexRange.first + i) fixed.add(i)
        }
        var emitted = 0
        var attempts = 0
        while (emitted < STRUCTURED_MOVE_CAP && attempts < STRUCTURED_MOVE_CAP * MOVE_ATTEMPT_STRIDE) {
            attempts++
            if (state.rng.nextBoolean() && fixed.size >= 2) {
                val i = fixed[state.rng.nextInt(fixed.size)]
                val j = fixed[state.rng.nextInt(fixed.size)]
                if (i == j || xs[i] == xs[j]) continue
                val vi = indexRange.first + j
                val vj = indexRange.first + i
                if (vi !in state.rootDomains[xs[i]] || vj !in state.rootDomains[xs[j]]) continue
                sink.addCompound(listOf(Move.IntSet(xs[i], vi), Move.IntSet(xs[j], vj)))
                emitted++
            } else {
                val i = state.rng.nextInt(n)
                val vp = state.assignment.intValue(xs[i])
                if (vp !in indexRange) continue
                val p = (vp - indexRange.first).toInt()
                if (xs[i] == xs[p]) continue
                val vi = indexRange.first + i
                if (vi !in state.rootDomains[xs[i]] || vp !in state.rootDomains[xs[p]]) continue
                sink.addCompound(listOf(Move.IntSet(xs[i], vi), Move.IntSet(xs[p], vp)))
                emitted++
            }
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        for (i in xs.indices) {
            val target = indexRange.first + i
            if (target !in state.rootDomains[xs[i]]) return false
            if (state.assumptions.isFrozenInt(xs[i]) && state.assignment.intValue(xs[i]) != target) return false
        }
        for (i in xs.indices) {
            if (!state.assumptions.isFrozenInt(xs[i])) state.assignment.setInt(xs[i], indexRange.first + i)
        }
        return true
    }

    private fun brokenPositions(state: LocalSearchState, ov: Int, nv: Long): Int {
        var bad = 0
        for (i in xs.indices) {
            val v = if (xs[i] == ov) nv else state.assignment.intValue(xs[i])
            if (v !in indexRange) {
                bad++
                continue
            }
            val target = xs[(v - indexRange.first).toInt()]
            val backVal = if (target == ov) nv else state.assignment.intValue(target)
            if (backVal != indexRange.first + i) bad++
        }
        return bad
    }

    companion object {
        const val STRUCTURED_MOVE_CAP: Int = 4
        const val MOVE_ATTEMPT_STRIDE: Int = 6
    }
}
