package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.ir.IntDomain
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
        var outer = if (max) Long.MIN_VALUE else Long.MAX_VALUE
        var inner = outer
        var innerVar = xs[0]
        for (i in xs) {
            val d = state.intDomains[i]
            val far = end(d, max)
            if (beyond(far, outer)) outer = far
            val near = end(d, !max)
            if (beyond(near, inner)) {
                inner = near
                innerVar = i
            }
        }
        if (beyond(end(state.intDomains[result], max), outer) &&
            !tighten(state, result, outer, upper = max, bounds(state, xs, upper = max))
        ) return false
        if (beyond(inner, end(state.intDomains[result], !max)) &&
            !tighten(state, result, inner, upper = !max, state.boundReason(innerVar, upper = !max))
        ) return false
        val limit = end(state.intDomains[result], max)
        var premisesComputed = false
        var premises: IntArray? = null
        for (i in xs) {
            if (!beyond(end(state.intDomains[i], max), limit)) continue
            if (!premisesComputed) {
                premises = state.boundReason(result, upper = max)
                premisesComputed = true
            }
            if (!tighten(state, i, limit, upper = max, premises)) return false
        }
        return true
    }

    // Whether `a` lies further than `b` towards the extremum this array takes.
    private fun beyond(a: Long, b: Long): Boolean = if (max) a > b else a < b

    private fun end(d: IntDomain, upper: Boolean): Long = if (upper) d.max else d.min

    private fun tighten(state: PropagationState, v: Int, bound: Long, upper: Boolean, premises: IntArray?): Boolean {
        val held = if (upper) state.tightenIntMax(v, bound, premises) else state.tightenIntMin(v, bound, premises)
        if (held) return true
        val crossed = state.boundReason(v, !upper)
        state.propagatorFailures[this] = when {
            premises == null -> crossed
            crossed == null -> premises
            else -> premises + crossed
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
