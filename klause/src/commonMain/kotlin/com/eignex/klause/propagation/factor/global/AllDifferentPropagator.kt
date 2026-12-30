package com.eignex.klause.propagation.factor.global

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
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
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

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
            val conflict = filterFixed(state, filteredVars, singles, premises)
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun filterFixed(
        state: PropagationState,
        active: IntArray,
        singles: IntArrayList,
        premises: IntArray,
    ): IntArray? {
        // Cache each fixed owner's single-literal reason so peer exclusions share one array and collapse in HallHoles.
        val reasonCache = MutableIntObjectMap<IntArray>()
        fun reasonFor(owner: Int): IntArray? {
            val cached = reasonCache[owner]
            if (cached != null) return if (cached === NO_FIXED_REASON) null else cached
            val built = hallReason(state, intArrayOf(owner), premises)
            reasonCache.put(owner, built ?: NO_FIXED_REASON)
            return built
        }

        val owners = if (singles.size > 1) MutableLongIntMap() else null
        if (owners != null) {
            for (variable in active) {
                state.finiteWork.check()
                val domain = state.intDomains[variable]
                if (!domain.isFixed || domain.min in exceptValues) continue
                val other = owners.getOrDefault(domain.min, -1)
                if (other >= 0) return intArrayOf(other, variable)
                owners.put(domain.min, variable)
            }
            if (singles.size == active.size) return null
        }

        var head = 0
        if (owners != null) {
            val initialCount = singles.size
            for (i in active.indices) {
                val target = active[i]
                if (state.intDomains[target].isFixed) continue
                val conflict = filterTargetAgainstBatch(
                    state, active, singles, initialCount, i, target, owners, ::reasonFor,
                )
                if (conflict != null) return conflict
                val newlyFixedConflict = recordFixedTarget(state, target, i, owners, singles)
                if (newlyFixedConflict != null) return newlyFixedConflict
            }
            head = initialCount
        }

        // Cascade newly fixed variables so chains of forced assignments settle in O(n) before Regin matching runs.
        while (head < singles.size) {
            val row = singles[head++]
            val owner = active[row]
            val value = state.intDomains[owner].min
            if (value in exceptValues) continue
            val reason = reasonFor(owner)
            for (i in active.indices) {
                state.checkFiniteWork()
                if (i == row) continue
                val target = active[i]
                val domain = state.intDomains[target]
                if (value !in domain) continue
                if (domain.isFixed || !state.excludeIntValue(target, value, reason)) {
                    return intArrayOf(owner, target)
                }
                val newlyFixedConflict = recordFixedTarget(state, target, i, owners, singles)
                if (newlyFixedConflict != null) return newlyFixedConflict
            }
        }
        return null
    }

    @Suppress("LongParameterList", "ReturnCount")
    private inline fun filterTargetAgainstBatch(
        state: PropagationState,
        active: IntArray,
        singles: IntArrayList,
        initialCount: Int,
        rowIndex: Int,
        target: Int,
        owners: MutableLongIntMap,
        reasonFor: (Int) -> IntArray?,
    ): IntArray? {
        val domain = state.intDomains[target]
        val span = domain.spanOrNull(initialCount.toLong())
        if (span != null) {
            span.forEachValue { value ->
                state.finiteWork.check()
                val owner = owners.getOrDefault(value, -1)
                if (owner >= 0 && !state.excludeIntValue(target, value, reasonFor(owner))) {
                    return intArrayOf(owner, target)
                }
            }
            return null
        }
        for (k in 0 until initialCount) {
            state.finiteWork.check()
            val row = singles[k]
            val owner = active[row]
            val value = state.intDomains[owner].min
            if (rowIndex == row || value in exceptValues || value !in state.intDomains[target]) continue
            if (state.intDomains[target].isFixed || !state.excludeIntValue(target, value, reasonFor(owner))) {
                return intArrayOf(owner, target)
            }
        }
        return null
    }

    private fun recordFixedTarget(
        state: PropagationState,
        target: Int,
        rowIndex: Int,
        owners: MutableLongIntMap?,
        singles: IntArrayList,
    ): IntArray? {
        val after = state.intDomains[target]
        if (!after.isFixed) return null
        if (owners != null && after.min !in exceptValues) {
            val other = owners.getOrDefault(after.min, -1)
            if (other >= 0) return intArrayOf(other, target)
            owners.put(after.min, target)
        }
        singles.add(rowIndex)
        return null
    }
}

private val NO_FIXED_REASON = IntArray(0)
