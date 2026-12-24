package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.numbers.saturatedDistance
import kotlin.math.abs

internal class AbsInvariant(private val operand: Int, private val result: Int) : RescoredInvariant() {
    private fun residual(input: Long, output: Long): Long =
        if (input == Long.MIN_VALUE) Long.MAX_VALUE else saturatedDistance(abs(input), output)

    override fun score(state: LocalSearchState, changed: Int, value: Long): Int = compressViolation(
        residual(
            if (changed == operand) value else state.assignment.intValue(operand),
            if (changed == result) value else state.assignment.intValue(result),
        ),
        state.violationSoftCap,
    )

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val input = state.assignment.intValue(operand)
        val output = state.assignment.intValue(result)
        fun propose(variable: Int, value: Long) {
            if (value != state.assignment.intValue(variable) && value in state.rootDomains[variable] &&
                score(state, variable, value) <= score(state)
            ) {
                sink.addChannelingIntSet(state, variable, value)
            }
        }
        if (input != Long.MIN_VALUE) propose(result, abs(input))
        if (output >= 0L) {
            propose(operand, output)
            if (output != 0L) propose(operand, -output)
        }
        if (operand == result && input < 0L) propose(operand, state.rootDomains[operand].clamp(0L))
    }
}
