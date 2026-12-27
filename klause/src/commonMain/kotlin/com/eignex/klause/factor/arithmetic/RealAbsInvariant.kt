package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import kotlin.math.abs
import kotlin.math.ceil

internal class RealAbsInvariant(private val operand: Int, private val result: Int) : RealScoreInvariant() {
    private fun degree(input: Double, output: Double, cap: Int, solveTolerance: Double): Int {
        val residual = abs(abs(input) - output)
        if (!residual.isFinite()) return compressViolation(Long.MAX_VALUE, cap)
        if (residual <= realResidualTolerance(solveTolerance)) return 0
        val units = ceil(residual / realResidualUnit(solveTolerance)).coerceAtMost(Long.MAX_VALUE.toDouble()).toLong()
        return compressViolation(maxOf(1L, units), cap)
    }

    override fun score(state: LocalSearchState, changed: Int, value: Double): Int = degree(
        if (changed == operand) value else state.assignment.realValue(operand),
        if (changed == result) value else state.assignment.realValue(result),
        state.violationSoftCap,
        state.realSolveTolerance,
    )

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val input = state.assignment.realValue(operand)
        val output = state.assignment.realValue(result)
        fun propose(variable: Int, value: Double) = sink.propose(state, variable, value, maximumScore = score(state))
        propose(result, abs(input))
        if (output >= 0.0) {
            propose(operand, output)
            if (output != 0.0) propose(operand, -output)
        }
        if (operand == result && input < 0.0) propose(operand, 0.0)
    }
}
