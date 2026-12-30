package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.POWER_FILTER_LIMIT
import com.eignex.klause.factor.arithmetic.integerPowerOrNull
import com.eignex.klause.factor.arithmetic.powerPreimage
import com.eignex.klause.factor.arithmetic.saturatedIntegerPower
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.util.arrays.emptyIntArray

internal class PowerPropagator(private val base: Int, private val exponent: Int, private val result: Int) : Propagator {
    private val variables = intArrayOf(base, result).distinct().toIntArray()

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (exponent == 0) {
            val rd = state.intDomains[result]
            if (1L <= rd.min && 1L >= rd.max) return true
            val empty = emptyIntArray()
            return state.tightenIntMin(result, 1L, empty) && state.tightenIntMax(result, 1L, empty)
        }
        val input = state.intDomains[base]
        val output = state.intDomains[result]
        val segments = if (exponent and 1 != 0) listOf(input.min to input.max) else
            listOf(input.min to minOf(-1L, input.max), maxOf(0L, input.min) to input.max)
        val supported = segments.mapNotNull { (lo, hi) ->
            powerPreimage(lo, hi, exponent, output.min, output.max) { state.work++ }
        }
        if (supported.isEmpty()) return false
        if (!tightenRange(state, base, supported.minOf { it.first }, supported.maxOf { it.second }) {
                state.composeIntVarAtomAntecedents(variables) ?: emptyIntArray()
            }
        ) {
            return false
        }
        val narrowed = state.intDomains[base]
        val first = saturatedIntegerPower(narrowed.min, exponent)
        val last = saturatedIntegerPower(narrowed.max, exponent)
        val lower = if (exponent and 1 == 0 && narrowed.min <= 0 && narrowed.max >= 0) 0L else minOf(first, last)
        // Recompute from the narrowed base bounds so holes crossed above are cited through them.
        if (!tightenRange(state, result, lower, maxOf(first, last)) {
                state.composeIntVarAtomAntecedents(base) ?: emptyIntArray()
            }
        ) {
            return false
        }
        return filterBaseValues(state) && filterResultValues(state)
    }

    private fun filterBaseValues(state: PropagationState): Boolean {
        val span = state.intDomains[base].spanOrNull(POWER_FILTER_LIMIT) ?: return true
        val values = LongArray(span.size) { span.valueAt(it) }
        for (i in 0 until values.size) {
            state.work++
            val value = values[i]
            val image = integerPowerOrNull(value, exponent)
            if (image == null || image !in state.intDomains[result] || (base == result && image != value)) {
                val reason = if (image != null && (base != result || image == value) &&
                    image !in state.intDomains[result]
                ) {
                    absentLiteral(state, result, image)
                } else {
                    emptyIntArray()
                }
                if (!state.excludeIntValue(base, value, reason)) return false
            }
        }
        return true
    }

    private fun filterResultValues(state: PropagationState): Boolean {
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
            if (!state.excludeIntValue(result, value, resultExclusionReason(state, value, roots))) return false
        }
        return true
    }

    private fun resultExclusionReason(state: PropagationState, value: Long, roots: List<Long>): IntArray {
        val domain = state.intDomains[base]
        var first = Lit.NONE
        var second = Lit.NONE
        for (root in roots) {
            if ((base == result && root != value) || root in domain) continue
            val lit = state.absenceLiteral(base, root)
            if (lit == Lit.NONE) continue
            if (first == Lit.NONE) first = lit else if (lit != first) second = lit
        }
        return when {
            second != Lit.NONE -> intArrayOf(first, second)
            first != Lit.NONE -> intArrayOf(first)
            else -> emptyIntArray()
        }
    }

    private fun absentLiteral(state: PropagationState, variable: Int, value: Long): IntArray {
        val literal = state.absenceLiteral(variable, value)
        return if (literal == Lit.NONE) emptyIntArray() else intArrayOf(literal)
    }
}
