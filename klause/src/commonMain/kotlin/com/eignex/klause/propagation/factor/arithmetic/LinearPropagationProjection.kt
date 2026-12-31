package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.holds
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal fun Linear.propagationView(): Propagator {
    if (hasRealStorage || realVars.isNotEmpty()) return NoPropagator
    if (boolLits.isNotEmpty()) return ExactDiscreteLinearPropagator(this)
    if (isImplied) {
        if (isRange) return ExactDiscreteLinearPropagator(this)
        return ImpliedLinearPropagator(activatorLit, boolVars, intVars, indicatedBody())
    }
    if (isEquivalent) return ReifiedLinearPropagator(activatorBoolVar, boolVars, intVars, indicatedBody())
    if (isRange) return LinearIntervalPropagator(this)
    return when (val s = storage) {
        is LinearStorage.Int64 -> if (s.primaryConstants.permitsCompactPropagation(reified = false)) {
            LinearPropagator(boolVars, intVars, s.primaryConstants.coeffs, vars, op, s.primaryConstants.bound)
        } else {
            LinearPropagator(
                intVars, vars, Array(vars.size) { s.exactCoeff(it) }, op, s.primaryConstants.exactBound,
            )
        }
        is LinearStorage.Wide -> LinearPropagator(
            intVars, vars, s.primaryConstants.coefficients.toTypedArray(), op, s.primaryConstants.bound,
        )
        is LinearStorage.Float64 -> NoPropagator
    }
}

private fun Linear.indicatedBody(): LinearRowBody {
    val integral = constants as IntegralConstants
    val integer = integral as? IntegerConstants
    return if (integer != null && integer.permitsCompactPropagation(reified = true)) {
        LinearRowBody(integer.coeffs, vars, op, integer.bound)
    } else {
        LinearRowBody(Array(vars.size) { integral.exactCoeff(it) }, vars, op, integral.exactBound)
    }
}

// Leaf-exact discrete propagator for implied rows and rows containing Boolean terms.
private class ExactDiscreteLinearPropagator(private val factor: Linear) : Propagator {
    private val bigInterval: LinearRowSet.Interval<BigInt>? =
        if (factor.isRange) factor.bigIntervalOrNull else null

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (factor.isImplied) {
            val v = Lit.variable(factor.activatorLit)
            val truth = state.boolValues[v] ?: return true
            if (!Lit.evaluate(factor.activatorLit, truth)) return true
        }
        val actTruth = if (factor.isEquivalent) {
            state.boolValues[factor.activatorBoolVar] ?: return true
        } else {
            true
        }
        for (lit in factor.boolLits) {
            if (state.boolValues[Lit.variable(lit)] == null) return true
        }
        for (v in factor.vars) {
            val dom = state.intDomains[v]
            if (dom.min != dom.max) return true
        }
        val integral = factor.constants as IntegralConstants
        var activity = BIG_ZERO
        val boolCount = factor.boolLits.size
        for (k in 0 until boolCount) {
            val lit = factor.boolLits[k]
            if (Lit.evaluate(lit, checkNotNull(state.boolValues[Lit.variable(lit)]))) {
                activity += integral.exactCoeff(k)
            }
        }
        for (k in factor.vars.indices) {
            activity += integral.exactCoeff(boolCount + k) * bigIntOf(state.intDomains[factor.vars[k]].min)
        }
        val holds = if (bigInterval != null) {
            val lo = bigInterval.lower
            val hi = bigInterval.upper
            (lo == null || activity >= lo) && (hi == null || activity <= hi)
        } else {
            factor.op.holds(activity.compareTo(integral.exactBound))
        }
        return if (factor.isEquivalent) holds == actTruth else holds
    }
}

internal fun IntegerConstants.permitsCompactPropagation(reified: Boolean): Boolean {
    // Endpoint complements can escape Long, and a widened interval cannot certify either endpoint.
    if (reified && (bound == Long.MIN_VALUE || bound == Long.MAX_VALUE)) return false
    // This coefficient budget keeps activity and residuals inside signed 128 bits even on full Long domains.
    var remaining = Long.MAX_VALUE
    for (index in 0 until coefficients.size) {
        val coefficient = coeff(index)
        if (coefficient == Long.MIN_VALUE) return false
        val magnitude = if (coefficient < 0L) -coefficient else coefficient
        if (magnitude > remaining) return false
        remaining -= magnitude
    }
    return true
}
