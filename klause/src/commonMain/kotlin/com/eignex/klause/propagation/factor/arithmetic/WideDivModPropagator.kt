package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.factor.arithmetic.wideDivModRows
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.propagation.factor.arithmetic.internals.wideEnforceRow
import com.eignex.klause.propagation.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.propagation.factor.arithmetic.internals.wideSumRange
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.negate

internal class WideDivModPropagator(private val relation: DivMod) : Propagator {
    private class AffineTerm(val vars: IntArray, val coeffs: Array<BigInt>, val constant: BigInt)

    private val rows = wideDivModRows(relation).map { row ->
        val constants = checkNotNull(row.integralConstants)
        LinearPropagator(row.intVars, row.vars, Array(row.vars.size) { constants.exactCoeff(it) },
            row.op, constants.exactBound)
    }
    private val dividendTerm: AffineTerm? = if (relation.convention == DivisionConvention.TRUNCATING) {
        checkNotNull(relation.wideDividend).toTerm()
    } else {
        null
    }
    private val remainderTerm: AffineTerm? = if (relation.convention == DivisionConvention.TRUNCATING) {
        checkNotNull(relation.wideRemainder).toTerm()
    } else {
        null
    }

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(relation.intVars)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (!rows.all { it.propagate(state, factorId) }) return false
        val dividend = dividendTerm ?: return true
        val remainder = checkNotNull(remainderTerm)
        return propagateTruncatingSign(state, dividend, remainder)
    }

    // Truncating division requires `(dividend >= 0 ∧ remainder >= 0) ∨ (dividend <= 0 ∧ remainder <= 0)`.
    private fun propagateTruncatingSign(state: PropagationState, dividend: AffineTerm, remainder: AffineTerm): Boolean {
        if (!propagateImpliedSign(state, dividend, remainder)) return false
        return propagateImpliedSign(state, remainder, dividend)
    }

    private fun propagateImpliedSign(state: PropagationState, premise: AffineTerm, target: AffineTerm): Boolean {
        val (lo, hi) = wideSumRange(state, premise.vars, premise.coeffs, constant = premise.constant)
        return when {
            lo > BIG_ZERO -> enforceSign(state, premise, target, nonNegative = true)
            hi < BIG_ZERO -> enforceSign(state, premise, target, nonNegative = false)
            else -> true
        }
    }

    private fun enforceSign(
        state: PropagationState,
        premise: AffineTerm,
        target: AffineTerm,
        nonNegative: Boolean,
    ): Boolean {
        val reason = wideSideReason(state, premise.vars, premise.coeffs, useLo = nonNegative, -1, null)
        val op = if (nonNegative) LinearOp.GE else LinearOp.LE
        return wideEnforceRow(state, target.vars, target.coeffs, op, target.constant.negate(), auxLit = null, reason)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectLinearTightenAntecedents(state, relation.intVars, excludeIdx = -1, extraLit = 0)

    private fun WideAffineInt.toTerm(): AffineTerm =
        AffineTerm(coefficients.keys.toIntArray(), coefficients.values.toTypedArray(), constant)
}
