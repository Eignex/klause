package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray

// Search state a [LocalSearchSession] carries across calls; absent fields fall back to strategy defaults.
internal class WarmState {
    private var weightSnapshot: FactorWeightBook? = null
    private var denseWeights: DoubleArray? = null
    private var activitySnapshot: SearchActivity? = null

    internal var factorWeights: DoubleArray?
        get() = denseWeights ?: weightSnapshot?.factorWeights
        set(value) {
            denseWeights = value
            weightSnapshot = null
        }

    // Indexed like TabuBook.touchCount; read by the ALNS activity-biased destroy operator.
    internal var activityTouches: IntArray?
        get() = activitySnapshot?.array()
        set(value) {
            activitySnapshot = value?.let(::SearchActivity)
        }

    // Kept across calls so best-ever aspiration sees the session's full history.
    internal var bestCostSeen: Long = Long.MAX_VALUE

    fun activityTouches(): IntArray = activityTouches ?: emptyIntArray()

    fun bestCostSeen(): Long = bestCostSeen

    fun reset() {
        factorWeights = null
        activitySnapshot = null
        bestCostSeen = Long.MAX_VALUE
    }

    internal fun applyTo(state: LocalSearchState) {
        applySteps(state).forEach { }
    }

    internal fun applySteps(state: LocalSearchState): Sequence<Unit> = sequence {
        weightSnapshot?.let { yieldAll(state.weights.restore(it)) }
        denseWeights?.let { weights ->
            if (weights.size == state.problem.numFactors) {
                yieldAll(state.weights.preparation())
                val target = state.weights.factorWeights
                for (from in weights.indices step INITIALIZATION_BATCH) {
                    weights.copyInto(target, from, from, minOf(from + INITIALIZATION_BATCH, weights.size))
                    yield(Unit)
                }
            }
        }
        activitySnapshot?.let { yieldAll(state.tabu.restoreActivity(it)) }
        if (bestCostSeen < state.bestCostSeen) state.bestCostSeen = bestCostSeen
    }

    internal fun captureFrom(state: LocalSearchState) {
        if (state.weights.allocated) {
            denseWeights = null
            weightSnapshot = state.weights.snapshot()
        }
        activitySnapshot = state.tabu.snapshotActivity()
        if (state.bestCostSeen < bestCostSeen) bestCostSeen = state.bestCostSeen
    }
}
