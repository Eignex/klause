package com.eignex.klause.factor.global

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate

internal class ValuePrecedeInvariant(private val s: Long, private val t: Long, private val xs: IntArray) :
    RescoredInvariant() {

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        var firstS = xs.size
        var firstBadT = -1
        for (i in xs.indices) {
            val v = state.assignment.intValue(xs[i])
            if (v == s) {
                firstS = i
                break
            }
            if (v == t && firstBadT < 0) firstBadT = i
        }
        if (firstBadT < 0 || firstBadT > firstS) return
        val badVar = xs[firstBadT]
        val badDom = state.rootDomains[badVar]
        for (cand in longArrayOf(badDom.min, badDom.max)) {
            if (cand != t && cand in badDom) {
                sink.addChannelingIntSet(state, badVar, cand)
                break
            }
        }
        for (i in 0..firstBadT) {
            val v = xs[i]
            if (s in state.rootDomains[v] && state.assignment.intValue(v) != s) {
                sink.addChannelingIntSet(state, v, s)
                break
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (xs.isEmpty()) return
        var emitted = 0
        var attempts = 0
        while (emitted < GLOBAL_STRUCTURED_MOVE_CAP &&
            attempts < GLOBAL_STRUCTURED_MOVE_CAP * GLOBAL_MOVE_ATTEMPT_STRIDE
        ) {
            attempts++
            val i = state.rng.nextInt(xs.size)
            val v = state.assignment.intValue(xs[i])
            val d = state.rootDomains[xs[i]]
            var pick: Long? = null
            var seen = 0
            d.forEachCandidate(state.rng) { w ->
                if (w != v && (w == s || (w != t && v != s))) {
                    seen++
                    if (state.rng.nextInt(seen) == 0) pick = w
                }
            }
            sink.addChannelingIntSet(state, xs[i], pick ?: continue)
            emitted++
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        for (i in xs.indices) {
            val v = xs[i]
            if (state.assumptions.isFrozenInt(v)) {
                if (state.assignment.intValue(v) == t) return false
                continue
            }
            val d = state.rootDomains[v]
            var pick: Long? = null
            d.forEachCandidate(state.rng) { if (pick == null && it != t) pick = it }
            state.assignment.setInt(v, pick ?: return false)
        }
        return true
    }

    // The occurrences of `t` before the first `s`.
    override fun score(state: LocalSearchState, changed: Int, value: Long): Int {
        var count = 0
        for (i in xs.indices) {
            val v = if (xs[i] == changed) value else state.assignment.intValue(xs[i])
            if (v == s && s != t) break
            if (v == t) count++
        }
        return compressViolation(count.toLong(), state.violationSoftCap)
    }
}
