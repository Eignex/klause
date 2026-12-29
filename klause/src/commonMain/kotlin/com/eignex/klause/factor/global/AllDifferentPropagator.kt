package com.eignex.klause.factor.global

import com.eignex.klause.factor.global.internals.ExceptValueIndex
import com.eignex.klause.factor.global.internals.ReginCache
import com.eignex.klause.factor.global.internals.boundsAllDifferentFilter
import com.eignex.klause.factor.global.internals.explainBoundsHall
import com.eignex.klause.factor.global.internals.hallReason
import com.eignex.klause.factor.global.internals.reginFilter
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet

internal class AllDifferentPropagator(
    private val vars: IntArray,
    private val presents: IntArray,
    private val exceptSet: LongArray,
    private val boundsConsistent: Boolean,
    private val exceptValues: LongHashSet,
) : Propagator {

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray?
        get() = if (boundsConsistent && presents.isEmpty() && exceptSet.isEmpty()) {
            IntEvent.boundEventWatches(vars)
        } else {
            null
        }

    // The Hall violators behind the last failure: their domains' union holds fewer values than they need.
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        hallReason(state, (state.refPayload[factorId] as? ReginCache)?.conflictVars ?: vars, presencePremises(state))

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainBoundsHall(
            state, vars, { OptionalPresence.wasPresent(presents, it, state, atTrail) }, payload, atTrail, atLevel,
        )

    // Filtering reasons only over definitely-present positions, so every prune and Hall conflict is
    // conditional on their presence literals.
    private fun presencePremises(state: PropagationState): IntArray {
        if (presents.isEmpty()) return emptyIntArray()
        val out = IntArrayList()
        for (i in presents.indices) {
            if (OptionalPresence.isDefinitelyPresent(presents, i, state)) out.add(Lit.negate(presents[i]))
        }
        return out.toIntArray()
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (boundsConsistent && presents.isEmpty() && exceptSet.isEmpty()) {
            val hall = boundsAllDifferentFilter(state, vars)
            if (hall != null) {
                val cache = (state.refPayload[factorId] as? ReginCache)
                    ?: ReginCache().also { state.refPayload[factorId] = it }
                cache.conflictVars = hall
                return false
            }
            return true
        }
        val filteredVars: IntArray = if (presents.isEmpty()) {
            vars
        } else {
            val acc = IntArrayList()
            for (i in vars.indices) {
                if (OptionalPresence.isDefinitelyPresent(presents, i, state)) acc.add(vars[i])
            }
            if (acc.size < 2) return true
            acc.toIntArray()
        }
        if (filteredVars.size < 2) return true
        // Every value has a different partner while both domains have at least two choices.
        if (filteredVars.size == 2 && filteredVars[0] != filteredVars[1] &&
            !state.intDomains[filteredVars[0]].isFixed && !state.intDomains[filteredVars[1]].isFixed
        ) return true
        val cache = (state.refPayload[factorId] as? ReginCache)
            ?: ReginCache(if (exceptSet.isEmpty()) null else ExceptValueIndex(exceptValues)).also {
                state.refPayload[factorId] = it
            }
        cache.conflictVars = null
        if (cache.fixpointHolds(state, filteredVars)) return true
        val premises = presencePremises(state)
        val singles = cache.newlyFixed(state, filteredVars)
        for (k in 0 until singles.size) {
            val row = singles[k]
            val owner = filteredVars[row]
            val value = state.intDomains[owner].min
            if (value in exceptValues) continue
            for (i in filteredVars.indices) {
                val target = filteredVars[i]
                val domain = state.intDomains[target]
                if (i == row || value !in domain) continue
                if (domain.isFixed ||
                    !state.excludeIntValue(target, value, hallReason(state, intArrayOf(owner), premises))
                ) {
                    cache.conflictVars = intArrayOf(owner, target)
                    return false
                }
            }
        }
        if (singles.size == filteredVars.size) return true
        val hall = reginFilter(state, filteredVars, exceptValues, cache, premises)
        if (hall != null) {
            cache.conflictVars = hall
            return false
        }
        return true
    }
}
