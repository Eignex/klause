package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.realResidualTolerance
import com.eignex.klause.factor.arithmetic.realResidualUnit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.compressExcess
import com.eignex.klause.localsearch.factor.compressViolation
import kotlin.math.abs

internal class RealAbsInvariant(private val operand: Int, private val result: Int) : RealScoreInvariant() {
    private fun degree(input: Double, output: Double, cap: Int, solveTolerance: Double): Int {
        val residual = abs(abs(input) - output)
        if (!residual.isFinite()) return compressViolation(Long.MAX_VALUE, cap)
        if (residual <= realResidualTolerance(solveTolerance)) return 0
        return compressExcess(residual, realResidualUnit(solveTolerance), cap)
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
