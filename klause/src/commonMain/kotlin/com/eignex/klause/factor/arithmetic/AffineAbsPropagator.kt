package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.wideEnforceRow
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.mergeReasons
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class AffineAbsPropagator(private val factor: Abs) : Propagator {
    private class RowTerms(
        val vars: IntArray,
        val coeffs: Array<BigInt>,
        val op: LinearOp,
        val bound: BigInt,
    )

    private val affineOperand = checkNotNull(factor.affineOperand)
    private val affineResult = checkNotNull(factor.affineResult)
    private val operandVars = affineOperand.coefficients.keys.toIntArray()
    private val operandCoeffs = Array(operandVars.size) { affineOperand.coefficients.getValue(operandVars[it]) }
    private val lowerRows = factor.linearForm.rows.map(::toRowTerms)
    private val positive = toRowTerms(affineResult.comparedTo(affineOperand, BIG_ONE, LinearOp.EQ))
    private val negative = toRowTerms(affineResult.comparedTo(affineOperand, -BIG_ONE, LinearOp.EQ))

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        for (row in lowerRows) if (!enforce(row, state, premises = null)) return false
        val (lo, hi) = range(affineOperand, state.intDomains)
        val magnitude = maxOf(lo.abs(), hi.abs())
        val upper = toRowTerms(affineResult.comparedTo(WideAffineInt(emptyMap(), magnitude), BIG_ONE, LinearOp.LE))
        if (!enforce(upper, state, operandBoundsPremises(state, magnitude))) return false
        val positivePossible = possible(positive, state)
        val negativePossible = possible(negative, state)
        if (!positivePossible && !negativePossible) {
            state.propagatorFailures[this] = mergeReasons(
                refutationReason(positive, state),
                refutationReason(negative, state),
            ) ?: emptyIntArray()
            return false
        }
        return when {
            lo >= BIG_ZERO -> enforce(positive, state, operandSideReason(state, useLo = true))
            !negativePossible -> enforce(positive, state, refutationReason(negative, state))
            hi <= BIG_ZERO -> enforce(negative, state, operandSideReason(state, useLo = false))
            !positivePossible -> enforce(negative, state, refutationReason(positive, state))
            else -> true
        }
    }

    private fun range(value: WideAffineInt, domains: Array<IntDomain>): Pair<BigInt, BigInt> {
        var lower = value.constant
        var upper = value.constant
        for ((variable, coefficient) in value.coefficients) {
            val domain = domains[variable]
            val first = coefficient * bigIntOf(domain.min)
            val last = coefficient * bigIntOf(domain.max)
            lower += minOf(first, last)
            upper += maxOf(first, last)
        }
        return lower to upper
    }

    private fun possible(row: RowTerms, state: PropagationState): Boolean {
        val (sumLo, sumHi) = wideSumRange(state, row.vars, row.coeffs)
        return sumLo <= row.bound && sumHi >= row.bound
    }

    private fun operandSideReason(state: PropagationState, useLo: Boolean): IntArray? =
        wideSideReason(state, operandVars, operandCoeffs, useLo, excludeIdx = -1, auxLit = null)

    private fun operandBoundsPremises(state: PropagationState, magnitude: BigInt): IntArray? {
        val (rootLo, rootHi) = range(affineOperand, state.rootDomains)
        val loSide = if (rootLo < -magnitude) operandSideReason(state, useLo = true) else null
        val hiSide = if (rootHi > magnitude) operandSideReason(state, useLo = false) else null
        return mergeReasons(loSide, hiSide)
    }

    private fun refutationReason(row: RowTerms, state: PropagationState): IntArray? {
        val (sumLo, _) = wideSumRange(state, row.vars, row.coeffs)
        return wideSideReason(state, row.vars, row.coeffs, useLo = sumLo > row.bound, excludeIdx = -1, auxLit = null)
    }

    private fun rowConflictReason(state: PropagationState, row: RowTerms, premises: IntArray?): IntArray {
        val (sumLo, _) = wideSumRange(state, row.vars, row.coeffs)
        val hasUpper = row.op == LinearOp.LE || row.op == LinearOp.EQ
        val useLo = hasUpper && sumLo > row.bound
        return wideSideReason(state, row.vars, row.coeffs, useLo, excludeIdx = -1, auxLit = null, premises)
            ?: emptyIntArray()
    }

    private fun enforce(row: RowTerms, state: PropagationState, premises: IntArray?): Boolean {
        val ok = wideEnforceRow(state, row.vars, row.coeffs, row.op, row.bound, auxLit = null, premises)
        if (!ok) state.propagatorFailures[this] = rowConflictReason(state, row, premises)
        return ok
    }

    private fun toRowTerms(row: LinearRow): RowTerms {
        val constants = row.constants as IntegralConstants
        val variables = IntArray(row.size) { Term.intVar(row.ref(it)) }
        val coefficients = Array(variables.size) { constants.exactCoeff(it) }
        return RowTerms(variables, coefficients, row.relation, constants.exactBound)
    }
}
