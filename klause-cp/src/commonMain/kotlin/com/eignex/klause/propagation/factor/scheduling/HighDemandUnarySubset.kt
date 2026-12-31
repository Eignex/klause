package com.eignex.klause.propagation.factor.scheduling

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_MAX_CAPACITY
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_MAX_SUBSET_TASKS
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_MAX_TOTAL_TASKS
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_MIN_SUBSET_TASKS
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_MIN_TOTAL_TASKS
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_TIME_LIMIT
import com.eignex.klause.factor.scheduling.HIGH_DEMAND_WINDOW_LIMIT
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.emptyIntArray

internal class HighDemandUnarySubset(
    private val starts: IntArray,
    private val durations: LongArray,
) {
    private val unary = DisjunctivePropagator(
        starts.distinct().toIntArray(), starts, durations, emptyIntArray(), emptyIntArray(), starts.size,
        reasonPrefix = REASON_TAG,
    )

    fun propagate(state: PropagationState, factorId: Int): Boolean {
        var first = Long.MAX_VALUE
        var last = Long.MIN_VALUE
        for (i in starts.indices) {
            state.checkFiniteWork()
            val domain = state.intDomains[starts[i]]
            if (domain.min < -HIGH_DEMAND_TIME_LIMIT || domain.max > HIGH_DEMAND_TIME_LIMIT) return true
            first = minOf(first, domain.min)
            last = maxOf(last, domain.max + durations[i])
        }
        // The window caps endpoint shaving; the time magnitudes leave headroom for reversed envelopes.
        if (last - first > HIGH_DEMAND_WINDOW_LIMIT) return true
        return unary.propagate(state, factorId)
    }

    fun conflictReason(state: PropagationState, factorId: Int): IntArray? = unary.conflictReason(state, factorId)

    fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int): IntArray? =
        unary.explain(state, factorId, payload.copyOfRange(1, payload.size), atTrail, atLevel)

    companion object {
        const val REASON_TAG = 5
    }
}

internal fun Cumulative.highDemandUnarySubset(): HighDemandUnarySubset? {
    if (unary || n !in HIGH_DEMAND_MIN_TOTAL_TASKS..HIGH_DEMAND_MAX_TOTAL_TASKS || presents.isNotEmpty() ||
        durationVars.isNotEmpty() || resourceVars.isNotEmpty() || capacityVar >= 0 ||
        capacity > HIGH_DEMAND_MAX_CAPACITY
    ) return null
    // Two selected tasks exceed capacity whenever they overlap; zero-duration tasks occupy no time.
    val tasks = starts.indices.filter { durations[it] > 0 && resources[it] > capacity / 2 }
    if (tasks.size !in HIGH_DEMAND_MIN_SUBSET_TASKS..HIGH_DEMAND_MAX_SUBSET_TASKS || tasks.size == n ||
        tasks.any { resources[it] > capacity || durations[it] > HIGH_DEMAND_WINDOW_LIMIT }
    ) return null
    return HighDemandUnarySubset(
        tasks.map { starts[it] }.toIntArray(), tasks.map { durations[it] }.toLongArray(),
    )
}
