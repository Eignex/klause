package com.eignex.klause.propagation.factor.global

import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.factor.global.TupleValues
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents

internal class AllDifferentTuplesPropagator(private val factor: AllDifferentTuples) : Propagator {
    // Full-row hashing supplies exact conflict detection without enumerating tuple pairs or filtering partial rows.
    override val initialIntEventWatches: IntArray =
        factor.intVars.map { IntEvent.pack(it, IntEvent.FIXED) }.toIntArray()

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (factor.repeatedTuple) {
            state.failureReason = IntArray(0)
            return false
        }
        val fixed = HashMap<TupleValues, Int>()
        for ((index, tuple) in factor.tuples.withIndex()) {
            state.work += 1L + tuple.size
            if (tuple.any { state.intDomains[it].min != state.intDomains[it].max }) continue
            val key = TupleValues(LongArray(tuple.size) { state.intDomains[tuple[it]].min })
            val previous = fixed.put(key, index) ?: continue
            state.failureReason = collectHoleAndBoundAntecedents(
                state, factor.tuples[previous] + tuple,
            ) ?: IntArray(0)
            return false
        }
        return true
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = state.failureReason
}
