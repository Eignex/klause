package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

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

internal fun Linear.scoringView(domains: Array<IntDomain>? = null): Invariant {
    when (val s = storage) {
        is LinearStorage.Float64 -> {
            if (boolLits.isNotEmpty() || isImplied) return FloatImpliedOrMixedScore(this)
            val intCoeffs = s.discreteCoefficients.toDoubleArray()
            val realCoeffs = s.realCoefficients.toDoubleArray()
            return if (s.isRange) {
                RealRowInvariant(
                    vars, intCoeffs, realVars, realCoeffs, LinearOp.EQ, 0.0, strict = false,
                    interval = s.intervalOrNull,
                )
            } else {
                RealRowInvariant(
                    vars, intCoeffs, realVars, realCoeffs, op, s.primaryConstants.bound, strict,
                    auxBoolVar = if (isEquivalent) activatorBoolVar else -1,
                )
            }
        }

        is LinearStorage.Int64, is LinearStorage.Wide -> {
            val bigInterval = if (isRange) {
                when (s) {
                    is LinearStorage.Int64 -> s.toBigInterval()
                    is LinearStorage.Wide -> checkNotNull(s.intervalOrNull)
                }
            } else {
                null
            }
            if (realVars.isNotEmpty()) {
                val form = linearForm ?: checkNotNull(guardedForm)
                return MixedExactLinearScore(
                    row = form.rows.last(),
                    interval = bigInterval,
                    impliedLit = if (isImplied) activatorLit else Lit.NONE,
                )
            }
            if (boolLits.isNotEmpty() || (isImplied && isRange)) {
                return ExactDiscreteLinearScore(this, bigInterval)
            }
            if (isRange) {
                return ExactLinearInvariant(constants as IntegralConstants, vars, LinearOp.EQ, interval = bigInterval)
            }
            val integral = constants as IntegralConstants
            val integer = integerConstants
            val compact = integer != null && (domains == null || !needsExactSum(integer, vars, domains))
            return when {
                isImplied -> if (compact) {
                    ImpliedLinearInvariant(activatorLit, integer.coeffs, vars, op, integer.bound)
                } else {
                    ExactLinearInvariant(
                        integral, vars, op,
                        reification = Linear.Reification.IMPLIED, activatorLit = activatorLit,
                    )
                }

                isEquivalent -> if (compact) {
                    ReifiedLinearInvariant(activatorBoolVar, integer.coeffs, vars, op, integer.bound)
                } else {
                    ExactLinearInvariant(
                        integral, vars, op,
                        reification = Linear.Reification.EQUIVALENT, activatorLit = activatorLit,
                    )
                }

                else -> if (compact) {
                    LinearInvariant(integer.coeffs, vars, op, integer.bound)
                } else {
                    ExactLinearInvariant(integral, vars, op)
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

private class ExactDiscreteLinearScore(
    private val factor: Linear,
    private val interval: LinearRowSet.Interval<BigInt>?,
) : Invariant {
    private val integral = factor.constants as IntegralConstants

    private fun score(
        state: LocalSearchState,
        changedInt: Int = -1,
        intValue: Long = 0L,
        flippedBool: Int = -1,
    ): Int {
        fun boolVal(v: Int): Boolean {
            val cur = state.assignment.boolValue(v)
            return if (v == flippedBool) !cur else cur
        }
        if (factor.isImplied) {
            if (!Lit.evaluate(factor.activatorLit, boolVal(Lit.variable(factor.activatorLit)))) return 0
        }
        var activity = BIG_ZERO
        val boolCount = factor.boolLits.size
        for (k in 0 until boolCount) {
            val lit = factor.boolLits[k]
            if (Lit.evaluate(lit, boolVal(Lit.variable(lit)))) {
                activity += integral.exactCoeff(k)
            }
        }
        for (k in factor.vars.indices) {
            val v = factor.vars[k]
            val value = if (v == changedInt) intValue else state.assignment.intValue(v)
            activity += integral.exactCoeff(boolCount + k) * bigIntOf(value)
        }
        val residual = if (interval != null) {
            when {
                interval.lower != null && activity < interval.lower -> interval.lower - activity
                interval.upper != null && activity > interval.upper -> activity - interval.upper
                else -> BIG_ZERO
            }
        } else {
            exactResidual(activity - integral.exactBound, factor.op)
        }
        fun degree(): Int {
            val capped = if (residual > bigIntOf(Long.MAX_VALUE)) Long.MAX_VALUE else residual.toLongExact()
            return compressViolation(capped, state.violationSoftCap)
        }
        if (!factor.isEquivalent) return if (residual == BIG_ZERO) 0 else degree()
        return reifiedDegree(boolVal(factor.activatorBoolVar), residual == BIG_ZERO, ::degree)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0
    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)
    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, changedInt = intVar, intValue = newValue) - score(state)
    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        score(state) - score(state, changedInt = intVar, intValue = oldValue)
    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state, flippedBool = boolVar) - score(state)
    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state) - score(state, flippedBool = boolVar)
}

// Heuristic score for Float64 Linear rows with Boolean terms or IMPLIED activation.
private class FloatImpliedOrMixedScore(private val factor: Linear) : Invariant {
    private val storage = factor.storage as LinearStorage.Float64

    private fun score(
        state: LocalSearchState,
        changedInt: Int = -1,
        intValue: Long = 0L,
        changedReal: Int = -1,
        realValue: Double = 0.0,
        flippedBool: Int = -1,
    ): Int {
        fun boolVal(v: Int): Boolean {
            val cur = state.assignment.boolValue(v)
            return if (v == flippedBool) !cur else cur
        }
        if (factor.isImplied && !Lit.evaluate(factor.activatorLit, boolVal(Lit.variable(factor.activatorLit)))) {
            return 0
        }
        var activity = 0.0
        val boolCount = factor.boolLits.size
        for (k in 0 until boolCount) {
            val lit = factor.boolLits[k]
            if (Lit.evaluate(lit, boolVal(Lit.variable(lit)))) {
                activity += storage.discreteCoefficients.at(k)
            }
        }
        for (k in factor.vars.indices) {
            val v = factor.vars[k]
            val value = if (v == changedInt) intValue else state.assignment.intValue(v)
            activity += storage.discreteCoefficients.at(boolCount + k) * value.toDouble()
        }
        for (k in factor.realVars.indices) {
            val r = factor.realVars[k]
            val value = if (r == changedReal) realValue else state.assignment.realValue(r)
            activity += storage.realCoefficients.at(k) * value
        }
        if (!activity.isFinite()) return state.violationSoftCap
        val iv = storage.intervalOrNull
        if (storage.isRange && iv != null) {
            val residual = when {
                iv.lower != null && activity < iv.lower -> iv.lower - activity
                iv.upper != null && activity > iv.upper -> activity - iv.upper
                else -> 0.0
            }
            if (residual == 0.0) return 0
            val scaled = kotlin.math.ceil(residual * 1e6).toLong()
            return maxOf(1, compressViolation(scaled, state.violationSoftCap))
        }
        val diff = activity - storage.primaryConstants.bound
        val holds = when (factor.op) {
            LinearOp.LE -> if (factor.strict) diff < 0.0 else diff <= 0.0
            LinearOp.GE -> if (factor.strict) diff > 0.0 else diff >= 0.0
            LinearOp.EQ -> diff == 0.0
            LinearOp.NE -> diff != 0.0
        }
        fun degree(): Int {
            val res = when (factor.op) {
                LinearOp.LE -> maxOf(0.0, diff)
                LinearOp.GE -> maxOf(0.0, -diff)
                LinearOp.EQ -> kotlin.math.abs(diff)
                LinearOp.NE -> if (diff == 0.0) 1.0 else 0.0
            }
            return if (!res.isFinite()) state.violationSoftCap else
                maxOf(1, compressViolation(kotlin.math.ceil(res * 1e6).toLong(), state.violationSoftCap))
        }
        if (!factor.isEquivalent) return if (holds) 0 else degree()
        return reifiedDegree(boolVal(factor.activatorBoolVar), holds, ::degree)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0
    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)
    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, changedInt = intVar, intValue = newValue) - score(state)
    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        score(state) - score(state, changedInt = intVar, intValue = oldValue)
    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int =
        score(state, changedReal = realVar, realValue = newValue) - score(state)
    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int =
        score(state) - score(state, changedReal = realVar, realValue = oldValue)
    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state, flippedBool = boolVar) - score(state)
    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state) - score(state, flippedBool = boolVar)
}

private fun exactCompare(diff: BigInt, op: LinearOp): Boolean = when (op) {
    LinearOp.LE -> diff <= BIG_ZERO
    LinearOp.GE -> diff >= BIG_ZERO
    LinearOp.EQ -> diff == BIG_ZERO
    LinearOp.NE -> diff != BIG_ZERO
}

private fun exactResidual(diff: BigInt, op: LinearOp): BigInt = when (op) {
    LinearOp.LE -> if (diff > BIG_ZERO) diff else BIG_ZERO
    LinearOp.GE -> if (diff < BIG_ZERO) -diff else BIG_ZERO
    LinearOp.EQ -> diff.abs()
    LinearOp.NE -> if (diff == BIG_ZERO) BIG_ONE else BIG_ZERO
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
