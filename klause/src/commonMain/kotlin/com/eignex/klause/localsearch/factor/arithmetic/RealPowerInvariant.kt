package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.compressViolation
import kotlin.math.abs
import kotlin.math.pow

internal class RealPowerInvariant(
    private val base: Int,
    private val exponent: Int,
    private val result: Int,
) : RealScoreInvariant() {
    override fun score(state: LocalSearchState, changed: Int, value: Double): Int {
        val input = if (changed == base) value else state.assignment.realValue(base)
        val output = if (changed == result) value else state.assignment.realValue(result)
        if (!input.isFinite()) return compressViolation(Long.MAX_VALUE, state.violationSoftCap)
        return numericalEqualityDegree(input.pow(exponent), output, state.violationSoftCap, state.realSolveTolerance)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val input = state.assignment.realValue(base)
        val output = state.assignment.realValue(result)
        val before = score(state)
        fun propose(variable: Int, value: Double) = sink.propose(state, variable, value, maximumScore = before - 1)
        propose(result, input.pow(exponent))
        if (exponent > 0 && (output >= 0.0 || exponent and 1 != 0)) {
            val magnitude = abs(output).pow(1.0 / exponent)
            propose(base, if (output < 0.0) -magnitude else magnitude)
            if (output > 0.0 && exponent and 1 == 0) propose(base, -magnitude)
        }
        if (base == result) {
            if (exponent > 0) propose(base, 0.0)
            propose(base, 1.0)
            if (exponent and 1 != 0) propose(base, -1.0)
        }
    }
}
