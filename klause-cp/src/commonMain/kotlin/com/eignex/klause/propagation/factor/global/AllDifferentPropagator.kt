package com.eignex.klause.propagation.factor.global

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.global.internals.AllDifferentConflict
import com.eignex.klause.propagation.factor.global.internals.ExceptValueIndex
import com.eignex.klause.propagation.factor.global.internals.ReginCache
import com.eignex.klause.propagation.factor.global.internals.boundsAllDifferentFilter
import com.eignex.klause.propagation.factor.global.internals.explainBoundsHall
import com.eignex.klause.propagation.factor.global.internals.hallReason
import com.eignex.klause.propagation.factor.global.internals.reginFilter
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

    // The Hall violators or Hall-implied bound tightening behind the last failure.
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val premises = presencePremises(state)
        val conflict = (state.refPayload[factorId] as? ReginCache)?.conflict
            ?: return hallReason(state, vars, premises)
        return conflict.toReason(state, premises)
    }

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
            val cache = state.refPayload[factorId] as? ReginCache
            cache?.conflict = null
            val conflict = boundsAllDifferentFilter(state, vars)
            if (conflict != null) {
                val target = cache ?: ReginCache().also { state.refPayload[factorId] = it }
                target.conflict = conflict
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
        cache.conflict = null
        if (cache.fixpointHolds(state, filteredVars)) return true
        val premises = presencePremises(state)
        val singles = cache.newlyFixed(state, filteredVars)
        if (!singles.isEmpty()) {
            val initialSingles = singles.size
            val except = exceptValues.takeUnless { it.isEmpty() }
            val conflict = state.filterFixedDistinct(filteredVars, singles, except, premises)
            if (conflict != null) {
                cache.conflict = AllDifferentConflict.Hall(conflict)
                return false
            }
            if (initialSingles == filteredVars.size) {
                cache.recordFixpoint(state, filteredVars)
                return true
            }
        }
        val conflict = reginFilter(
            state,
            filteredVars,
            exceptValues,
            cache,
            premises,
            fixedExcluded = exceptValues.isEmpty(),
        )
        if (conflict != null) {
            cache.conflict = conflict
            return false
        }
        return true
    }
}
