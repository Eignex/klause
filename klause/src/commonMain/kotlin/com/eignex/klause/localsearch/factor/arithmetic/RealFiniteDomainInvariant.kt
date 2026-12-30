package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import kotlin.math.abs

internal class RealFiniteDomainInvariant(
    private val factor: RealFiniteDomain,
) : RealScoreInvariant(), VariableJumpInvariant {
    private val variable = factor.variable

    override fun score(state: LocalSearchState, changed: Int, value: Double): Int {
        val current = if (changed == variable) value else state.assignment.realValue(variable)
        val nearest = nearestValue(current)
        return numericalEqualityDegree(nearest, current, state.violationSoftCap, state.realSolveTolerance)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val current = state.assignment.realValue(variable)
        val before = score(state)
        if (before == 0) return
        val index = nearestIndex(current)
        sink.propose(state, variable, factor.valueAt(index), maximumScore = before - 1)
        if (index > 0) sink.propose(state, variable, factor.valueAt(index - 1), maximumScore = before - 1)
        if (index + 1 < factor.size) {
            sink.propose(state, variable, factor.valueAt(index + 1), maximumScore = before - 1)
        }
    }

    override fun proposeRealJumps(state: LocalSearchState, factorId: Int, realVar: Int, sink: MoveSink) {
        if (realVar != variable) return
        val current = state.assignment.realValue(variable)
        val lo = state.problem.realLower[variable]
        val hi = state.problem.realUpper[variable]
        val limit = minOf(factor.size, state.tuning.wideDomainDraws)
        if (factor.size <= limit) {
            for (i in 0 until factor.size) {
                val candidate = factor.valueAt(i)
                if (candidate != current && candidate in lo..hi) sink.addRealSet(variable, candidate)
            }
            return
        }
        val center = nearestIndex(current)
        val half = limit / 2
        val from = (center - half).coerceAtLeast(0)
        val until = (from + limit).coerceAtMost(factor.size)
        for (i in from until until) {
            val candidate = factor.valueAt(i)
            if (candidate != current && candidate in lo..hi) sink.addRealSet(variable, candidate)
        }
    }

    private fun nearestValue(current: Double): Double = factor.valueAt(nearestIndex(current))

    private fun nearestIndex(current: Double): Int {
        val n = factor.size
        if (n <= 1 || !current.isFinite()) return 0
        var lo = 0
        var hi = n - 1
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (factor.valueAt(mid) < current) lo = mid + 1 else hi = mid
        }
        if (lo == 0) return 0
        val right = factor.valueAt(lo)
        val left = factor.valueAt(lo - 1)
        return if (abs(current - left) <= abs(right - current)) lo - 1 else lo
    }
}
