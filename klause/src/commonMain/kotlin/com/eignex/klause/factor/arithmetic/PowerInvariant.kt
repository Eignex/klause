package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.numbers.saturatedDistance

internal class PowerInvariant(private val base: Int, private val exponent: Int, private val result: Int) :
    RescoredInvariant() {
    private fun residual(input: Long, output: Long): Long =
        integerPowerOrNull(input, exponent)?.let { saturatedDistance(it, output) } ?: Long.MAX_VALUE

    override fun score(state: LocalSearchState, changed: Int, value: Long): Int = compressViolation(
        residual(
            if (changed == base) value else state.assignment.intValue(base),
            if (changed == result) value else state.assignment.intValue(result),
        ),
        state.violationSoftCap,
    )

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val before = score(state)
        if (before == 0) return
        fun propose(variable: Int, value: Long) {
            if (value in state.rootDomains[variable] && value != state.assignment.intValue(variable) &&
                score(state, variable, value) <= before) sink.addChannelingIntSet(state, variable, value)
        }
        integerPowerOrNull(state.assignment.intValue(base), exponent)?.let { propose(result, it) }
        if (exponent == 0) return
        val domain = state.rootDomains[base]
        val output = state.assignment.intValue(result)
        val segments = if (exponent and 1 != 0) listOf(domain.min to domain.max) else
            listOf(domain.min to minOf(-1L, domain.max), maxOf(0L, domain.min) to domain.max)
        for ((lo, hi) in segments) {
            val roots = powerPreimage(lo, hi, exponent, output, output) ?: continue
            propose(base, roots.first)
            if (roots.second != roots.first) propose(base, roots.second)
        }
        super.proposeRepairMoves(state, factorId, sink)
    }
}
