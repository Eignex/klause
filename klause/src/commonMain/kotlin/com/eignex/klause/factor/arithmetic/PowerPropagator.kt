package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.absenceLiteral

internal class PowerPropagator(private val base: Int, private val exponent: Int, private val result: Int) : Propagator {
    private val variables = intArrayOf(base, result).distinct().toIntArray()

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        var premisesComputed = false
        var cachedPremises: IntArray? = null
        fun premises(): IntArray? {
            if (!premisesComputed) {
                cachedPremises = state.composeIntVarAtomAntecedents(variables)
                premisesComputed = true
            }
            return cachedPremises
        }
        if (exponent == 0) {
            val rd = state.intDomains[result]
            if (1L <= rd.min && 1L >= rd.max) return true
            val p = premises()
            return state.tightenIntMin(result, 1L, p) && state.tightenIntMax(result, 1L, p)
        }
        val input = state.intDomains[base]
        val output = state.intDomains[result]
        val segments = if (exponent and 1 != 0) listOf(input.min to input.max) else
            listOf(input.min to minOf(-1L, input.max), maxOf(0L, input.min) to input.max)
        val supported = segments.mapNotNull { (lo, hi) ->
            powerPreimage(lo, hi, exponent, output.min, output.max) { state.work++ }
        }
        if (supported.isEmpty()) return false
        val baseMin = supported.minOf { it.first }
        val baseMax = supported.maxOf { it.second }
        if (baseMin > input.min || baseMax < input.max) {
            val p = premises()
            if (baseMin > input.min && !state.tightenIntMin(base, baseMin, p)) return false
            if (baseMax < state.intDomains[base].max && !state.tightenIntMax(base, baseMax, p)) return false
        }
        val narrowed = state.intDomains[base]
        val first = saturatedIntegerPower(narrowed.min, exponent)
        val last = saturatedIntegerPower(narrowed.max, exponent)
        val lower = if (exponent and 1 == 0 && narrowed.min <= 0 && narrowed.max >= 0) 0L else minOf(first, last)
        val upper = maxOf(first, last)
        if (lower > output.min || upper < output.max) {
            val p = premises()
            if (lower > output.min && !state.tightenIntMin(result, lower, p)) return false
            if (upper < state.intDomains[result].max && !state.tightenIntMax(result, upper, p)) return false
        }
        val span = state.intDomains[base].spanOrNull(POWER_FILTER_LIMIT)
        val values = span?.let { LongArray(it.size) { i -> it.valueAt(i) } }
        if (values != null) for (i in 0 until values.size) {
            state.work++
            val value = values[i]
            val image = integerPowerOrNull(value, exponent)
            if (image == null || image !in state.intDomains[result] || (base == result && image != value)) {
                val p = premises()
                val reason = if (image != null && image !in state.intDomains[result])
                    (p ?: intArrayOf()) + absentLiteral(state, result, image) else p
                if (!state.excludeIntValue(base, value, reason)) return false
            }
        }
        val resultSpan = state.intDomains[result].spanOrNull(POWER_FILTER_LIMIT) ?: return true
        val results = LongArray(resultSpan.size) { resultSpan.valueAt(it) }
        for (i in 0 until results.size) {
            state.work++
            val value = results[i]
            val roots = if (exponent and 1 != 0) {
                listOfNotNull(
                    powerPreimage(Long.MIN_VALUE, Long.MAX_VALUE, exponent, value, value) { state.work++ }?.first,
                )
            } else listOfNotNull(
                powerPreimage(Long.MIN_VALUE, -1L, exponent, value, value) { state.work++ }?.first,
                powerPreimage(0L, Long.MAX_VALUE, exponent, value, value) { state.work++ }?.first,
            )
            if (roots.any { it in state.intDomains[base] && (base != result || it == value) }) continue
            val reason = (state.composeIntVarAtomAntecedents(variables) ?: intArrayOf()) +
                roots.filter { it !in state.intDomains[base] }.flatMap { absentLiteral(state, base, it).toList() }
            if (!state.excludeIntValue(result, value, reason)) return false
        }
        return true
    }

    private fun absentLiteral(state: PropagationState, variable: Int, value: Long): IntArray {
        val literal = state.absenceLiteral(variable, value)
        return if (literal == Lit.NONE) intArrayOf() else intArrayOf(literal)
    }
}
