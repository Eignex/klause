package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.RescoredInvariant
import com.eignex.klause.localsearch.factor.compressViolation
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
        val current = score(state)
        if (input != Long.MIN_VALUE) sink.propose(state, result, abs(input), current)
        if (output >= 0L) {
            sink.propose(state, operand, output, current)
            if (output != 0L) sink.propose(state, operand, -output, current)
        }
        if (operand == result && input < 0L) {
            sink.propose(state, operand, state.rootDomains[operand].clamp(0L), current)
        }
    }
}
