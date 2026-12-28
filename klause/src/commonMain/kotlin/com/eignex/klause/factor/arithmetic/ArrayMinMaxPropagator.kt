package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundReason
import com.eignex.klause.propagation.currentBoundLiteral
import com.eignex.util.collections.IntArrayList

internal class ArrayMinMaxPropagator(
    private val result: Int,
    private val xs: IntArray,
    private val max: Boolean,
    val intVars: IntArray,
) : Propagator {

    // Propagation reads only bounds, so interior VALUE_REMOVED wakes are skipped.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this] ?: collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0)

    // Each step cites only the side it reads: the result's bound against every term's bound on the same side,
    // and one term's opposite bound for the result's other bound. A step that fails also cites the bound it
    // crossed.
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        if (max) {
            var hiBound = Long.MIN_VALUE
            var loBound = Long.MIN_VALUE
            var loVar = xs[0]
            for (i in xs) {
                val d = state.intDomains[i]
                if (d.max > hiBound) hiBound = d.max
                if (d.min > loBound) {
                    loBound = d.min
                    loVar = i
                }
            }
            if (hiBound < state.intDomains[result].max) {
                val termsUpper = bounds(state, xs, upper = true)
                if (!state.tightenIntMax(result, hiBound, termsUpper)) {
                    return fail(state, termsUpper, result, upper = false)
                }
            }
            if (loBound > state.intDomains[result].min) {
                val termLower = state.boundReason(loVar, upper = false)
                if (!state.tightenIntMin(result, loBound, termLower)) {
                    return fail(state, termLower, result, upper = true)
                }
            }
            val rMax = state.intDomains[result].max
            var resultUpperComputed = false
            var resultUpper: IntArray? = null
            for (i in xs) {
                if (rMax >= state.intDomains[i].max) continue
                if (!resultUpperComputed) {
                    resultUpper = state.boundReason(result, upper = true)
                    resultUpperComputed = true
                }
                if (!state.tightenIntMax(i, rMax, resultUpper)) return fail(state, resultUpper, i, upper = false)
            }
        } else {
            var loBound = Long.MAX_VALUE
            var hiBound = Long.MAX_VALUE
            var hiVar = xs[0]
            for (i in xs) {
                val d = state.intDomains[i]
                if (d.min < loBound) loBound = d.min
                if (d.max < hiBound) {
                    hiBound = d.max
                    hiVar = i
                }
            }
            if (loBound > state.intDomains[result].min) {
                val termsLower = bounds(state, xs, upper = false)
                if (!state.tightenIntMin(result, loBound, termsLower)) {
                    return fail(state, termsLower, result, upper = true)
                }
            }
            if (hiBound < state.intDomains[result].max) {
                val termUpper = state.boundReason(hiVar, upper = true)
                if (!state.tightenIntMax(result, hiBound, termUpper)) {
                    return fail(state, termUpper, result, upper = false)
                }
            }
            val rMin = state.intDomains[result].min
            var resultLowerComputed = false
            var resultLower: IntArray? = null
            for (i in xs) {
                if (rMin <= state.intDomains[i].min) continue
                if (!resultLowerComputed) {
                    resultLower = state.boundReason(result, upper = false)
                    resultLowerComputed = true
                }
                if (!state.tightenIntMin(i, rMin, resultLower)) return fail(state, resultLower, i, upper = true)
            }
        }
        return true
    }

    private fun fail(state: PropagationState, premises: IntArray?, crossed: Int, upper: Boolean): Boolean {
        val extra = state.boundReason(crossed, upper)
        state.propagatorFailures[this] = when {
            premises == null -> extra
            extra == null -> premises
            else -> premises + extra
        }
        return false
    }

    private fun bounds(state: PropagationState, vars: IntArray, upper: Boolean): IntArray? {
        val out = IntArrayList()
        for (v in vars) {
            val literal = state.currentBoundLiteral(v, upper)
            if (literal != Lit.NONE) out.add(literal)
        }
        return if (out.size == 0) null else out.toIntArray()
    }
}
