package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.Invariant

internal val Linear.hasLiveLpCoefficients: Boolean get() = !isUnconditional

internal val Linear.estimatedLpRows: Long
    get() = when {
        isEquivalent -> 2L
        isRange -> 2L
        isImplied && op == LinearOp.EQ -> 2L
        else -> 1L
    }

internal fun Linear.scoringView(domains: Array<IntDomain>? = null): Invariant = when (val s = storage) {
    is LinearStorage.Float64 -> FloatLinearInvariant.ofFloatStorage(this, s)

    is LinearStorage.Int64, is LinearStorage.Wide -> {
        val bigInterval = if (isRange) bigIntervalOrNull else null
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
