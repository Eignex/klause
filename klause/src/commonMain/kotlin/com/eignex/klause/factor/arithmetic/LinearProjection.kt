package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal val Linear.hasLiveLpCoefficients: Boolean get() = !isUnconditional

internal val Linear.estimatedLpRows: Long
    get() = when {
        isEquivalent -> 2L
        isRange -> 2L
        isImplied && op == LinearOp.EQ -> 2L
        else -> 1L
    }

internal fun Linear.propagationView(): Propagator {
    if (hasRealStorage || realVars.isNotEmpty()) return NoPropagator
    if (boolLits.isNotEmpty()) return ExactDiscreteLinearPropagator(this)
    if (isImplied) {
        if (isRange) return ExactDiscreteLinearPropagator(this)
        val integral = constants as IntegralConstants
        val integer = integral as? IntegerConstants
        return if (integer != null && integer.permitsCompactPropagation(reified = true)) {
            ImpliedLinearPropagator(activatorLit, boolVars, intVars, integer.coeffs, vars, op, integer.bound)
        } else {
            val coefficients = Array(vars.size) { integral.exactCoeff(it) }
            WideImpliedLinearPropagator(
                activatorLit, boolVars, intVars, coefficients, vars, op, integral.exactBound,
            )
        }
    }
    if (isEquivalent) {
        val integral = constants as IntegralConstants
        val integer = integral as? IntegerConstants
        return if (integer != null && integer.permitsCompactPropagation(reified = true)) {
            ReifiedLinearPropagator(activatorBoolVar, boolVars, intVars, integer.coeffs, vars, op, integer.bound)
        } else {
            val coefficients = Array(vars.size) { integral.exactCoeff(it) }
            WideReifiedLinearPropagator(
                activatorBoolVar, boolVars, intVars, coefficients, vars, op, integral.exactBound,
            )
        }
    }
    if (isRange) return LinearIntervalPropagator(this)
    return when (val s = storage) {
        is LinearStorage.Int64 -> if (s.primaryConstants.permitsCompactPropagation(reified = false)) {
            LinearPropagator(boolVars, intVars, s.primaryConstants.coeffs, vars, op, s.primaryConstants.bound)
        } else {
            WideLinearPropagator(
                intVars, vars, Array(vars.size) { s.exactCoeff(it) }, op, s.primaryConstants.exactBound,
            )
        }
        is LinearStorage.Wide -> WideLinearPropagator(
            intVars, vars, s.primaryConstants.coefficients.toTypedArray(), op, s.primaryConstants.bound,
        )
        is LinearStorage.Float64 -> NoPropagator
    }
}

internal fun Linear.scoringView(domains: Array<IntDomain>? = null): Invariant = when (val s = storage) {
    is LinearStorage.Float64 -> FloatLinearInvariant.ofFloatStorage(this, s)

    is LinearStorage.Int64, is LinearStorage.Wide -> {
        val bigInterval = if (isRange) {
            when (s) {
                is LinearStorage.Int64 -> s.toBigInterval()
                is LinearStorage.Wide -> checkNotNull(s.intervalOrNull)
            }
        } else {
            null
        }
        when {
            realVars.isNotEmpty() -> FloatLinearInvariant.ofExactMixed(this, bigInterval)

            boolLits.isNotEmpty() || isRange -> ExactLinearInvariant(
                constants as IntegralConstants, vars, if (isRange) LinearOp.EQ else op,
                reification = reification, activatorLit = activatorLit, interval = bigInterval, boolLits = boolLits,
            )

            else -> {
                val integral = constants as IntegralConstants
                val integer = integerConstants
                val compact = integer != null && (domains == null || !needsExactSum(integer, vars, domains))
                if (compact) {
                    LinearInvariant(integer.coeffs, vars, op, integer.bound, reification, activatorLit)
                } else {
                    ExactLinearInvariant(integral, vars, op, reification, activatorLit)
                }
            }
        }
    }
}

// Leaf-exact discrete propagator for implied rows and rows containing Boolean terms.
private class ExactDiscreteLinearPropagator(private val factor: Linear) : Propagator {
    private val bigInterval: LinearRowSet.Interval<BigInt>? = if (factor.isRange) {
        when (val s = factor.storage) {
            is LinearStorage.Int64 -> s.toBigInterval()
            is LinearStorage.Wide -> checkNotNull(s.intervalOrNull)
            is LinearStorage.Float64 -> null
        }
    } else {
        null
    }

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
            (bigInterval.lower == null || activity >= bigInterval.lower) &&
                (bigInterval.upper == null || activity <= bigInterval.upper)
        } else {
            exactCompare(activity - integral.exactBound, factor.op)
        }
        return if (factor.isEquivalent) holds == actTruth else holds
    }
}

private fun exactCompare(diff: BigInt, op: LinearOp): Boolean = when (op) {
    LinearOp.LE -> diff <= BIG_ZERO
    LinearOp.GE -> diff >= BIG_ZERO
    LinearOp.EQ -> diff == BIG_ZERO
    LinearOp.NE -> diff != BIG_ZERO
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
