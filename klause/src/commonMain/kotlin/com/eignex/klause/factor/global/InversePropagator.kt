package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.global.internals.InverseCache
import com.eignex.klause.factor.global.internals.ReginDeletionMirror
import com.eignex.klause.factor.global.internals.explainBoundsHall
import com.eignex.klause.factor.global.internals.hallReason
import com.eignex.klause.factor.global.internals.attributedInverseFilter
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.LongHashSet

internal class InversePropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val f: IntArray,
    private val g: IntArray,
    private val fOffset: Int,
    private val gOffset: Int,
    private val fIndexOf: IntIntMap,
    private val gIndexOf: IntIntMap,
) : Propagator {

    private val disjoint = fIndexOf.size == f.size && gIndexOf.size == g.size && f.none(gIndexOf::contains)

    // Channel GAC reads interior domains; the dirty-variable delta scopes the O(n²) sweep to changed rows.
    override val initialIntEventWatches: IntArray = run {
        val distinct = intVars.toHashSet()
        val out = IntArray(distinct.size * IntEvent.COUNT)
        var w = 0
        for (v in distinct) {
            out[w++] = IntEvent.pack(v, IntEvent.LB_RAISED)
            out[w++] = IntEvent.pack(v, IntEvent.UB_LOWERED)
            out[w++] = IntEvent.pack(v, IntEvent.VALUE_REMOVED)
            out[w++] = IntEvent.pack(v, IntEvent.FIXED)
        }
        out
    }

    override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]?.let { hallReason(state, it, emptyIntArray()) }
            ?: collectHoleAndBoundAntecedents(
                state,
                (state.refPayload[factorId] as? InverseCache)?.conflictVars ?: intVars,
            )

    // The matchings' bounds fallback tags each side: 0 for [f], 1 for [g].
    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainBoundsHall(state, if (payload[1] == 0) f else g, { true }, payload, atTrail, atLevel)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val cache = (state.refPayload[factorId] as? InverseCache) ?: run {
            val fresh = InverseCache()
            state.refPayload[factorId] = fresh
            fresh
        }
        cache.conflictVars = null
        state.propagatorFailures.remove(this)
        val full = !cache.initialized
        val fDirty = BooleanArray(f.size)
        val gDirty = BooleanArray(g.size)
        if (!full) {
            for (v in state.drainIntEventDirtyVars(factorId)) {
                val fi = fIndexOf[v]
                if (fi >= 0) fDirty[fi] = true
                val gi = gIndexOf[v]
                if (gi >= 0) gDirty[gi] = true
            }
        } else {
            state.drainIntEventDirtyVars(factorId)
        }
        val gLo = gOffset.toLong()
        val gHi = gLo + g.size - 1
        for (i in f.indices) {
            if (!state.tightenIntMin(f[i], gLo)) {
                cache.conflictVars = intArrayOf(f[i])
                return false
            }
            if (!state.tightenIntMax(f[i], gHi)) {
                cache.conflictVars = intArrayOf(f[i])
                return false
            }
        }
        val fLo = fOffset.toLong()
        val fHi = fLo + f.size - 1
        for (i in g.indices) {
            if (!state.tightenIntMin(g[i], fLo)) {
                cache.conflictVars = intArrayOf(g[i])
                return false
            }
            if (!state.tightenIntMax(g[i], fHi)) {
                cache.conflictVars = intArrayOf(g[i])
                return false
            }
        }
        for (i in f.indices) {
            val d = state.intDomains[f[i]]
            if (d.min != d.max) continue
            val gIdxLong = d.min - gOffset
            if (gIdxLong !in g.indices) {
                cache.conflictVars = intArrayOf(f[i])
                return false
            }
            val gIdx = gIdxLong.toInt()
            val ant = state.composeIntVarAtomAntecedents(intArrayOf(f[i]))
            if (!state.tightenIntMin(g[gIdx], i.toLong() + fOffset, ant)) {
                cache.conflictVars = intArrayOf(f[i], g[gIdx])
                return false
            }
            if (!state.tightenIntMax(g[gIdx], i.toLong() + fOffset, ant)) {
                cache.conflictVars = intArrayOf(f[i], g[gIdx])
                return false
            }
        }
        for (i in g.indices) {
            val d = state.intDomains[g[i]]
            if (d.min != d.max) continue
            val fIdxLong = d.min - fOffset
            if (fIdxLong !in f.indices) {
                cache.conflictVars = intArrayOf(g[i])
                return false
            }
            val fIdx = fIdxLong.toInt()
            val ant = state.composeIntVarAtomAntecedents(intArrayOf(g[i]))
            if (!state.tightenIntMin(f[fIdx], i.toLong() + gOffset, ant)) {
                cache.conflictVars = intArrayOf(g[i], f[fIdx])
                return false
            }
            if (!state.tightenIntMax(f[fIdx], i.toLong() + gOffset, ant)) {
                cache.conflictVars = intArrayOf(g[i], f[fIdx])
                return false
            }
        }
        fun fChanged(i: Int) = full || fDirty[i]
        fun gChanged(j: Int) = full || gDirty[j]
        fun pair(i: Int, gIdx: Int): Boolean {
            val jVal = gIdx.toLong() + gOffset
            val iVal = i.toLong() + fOffset
            val fHas = jVal in state.intDomains[f[i]]
            val gHas = iVal in state.intDomains[g[gIdx]]
            // Each direction rests on the one membership the other side lacks.
            if (fHas && !gHas) {
                val ant = intArrayOf(Lit.make(state.atomVarEq(g[gIdx], iVal), true))
                if (!state.excludeIntValue(f[i], jVal, ant)) {
                    cache.conflictVars = intArrayOf(f[i], g[gIdx])
                    return false
                }
            } else if (!fHas && gHas) {
                val ant = intArrayOf(Lit.make(state.atomVarEq(f[i], jVal), true))
                if (!state.excludeIntValue(g[gIdx], iVal, ant)) {
                    cache.conflictVars = intArrayOf(f[i], g[gIdx])
                    return false
                }
            }
            return true
        }
        for (i in f.indices) {
            if (!fChanged(i)) continue
            for (gIdx in g.indices) if (!pair(i, gIdx)) return false
        }
        for (gIdx in g.indices) {
            if (!gChanged(gIdx)) continue
            for (i in f.indices) {
                if (fChanged(i)) continue
                if (!pair(i, gIdx)) return false
            }
        }
        val singleMatching = disjoint &&
            (f.size <= DEFAULT_DOMAIN_WALK_CAP || intVars.all {
                state.intDomains[it].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null
            })
        val mirror = if (singleMatching) matchingMirror(state, cache) else null
        val fHall = attributedInverseFilter(state, f, NO_EXCEPT, cache.fRegin, side = 0, mirror = mirror)
        if (fHall != null) {
            if (cache.conflictVars == null) state.propagatorFailures[this] = fHall
            return false
        }
        // At channel closure both arrays represent the same edges of a square bipartite graph.
        // Its perfect matchings support both directions. Bounds filtering has no such guarantee.
        if (!singleMatching) {
            val gHall = attributedInverseFilter(state, g, NO_EXCEPT, cache.gRegin, side = 1)
            if (gHall != null) {
                state.propagatorFailures[this] = gHall
                return false
            }
        }
        cache.initialized = true
        return true
    }

    private fun matchingMirror(state: PropagationState, cache: InverseCache): ReginDeletionMirror {
        val compactRoot = !state.undoLogging && state.currentLevel == 0 && state.undo.size == 0
        return ReginDeletionMirror { row, value, reason ->
            val reverse = g[(value - gOffset).toInt()]
            val image = row.toLong() + fOffset
            val ok = image !in state.intDomains[reverse] ||
                state.excludeIntValue(reverse, image, if (compactRoot) null else reason)
            // An empty reverse domain can arise before channel closure, even if forward has a perfect matching.
            if (!ok) cache.conflictVars = intVars
            ok
        }
    }

    companion object {
        val NO_EXCEPT = LongHashSet()
    }
}
