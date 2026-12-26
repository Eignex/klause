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
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

private val LONG_MAX = bigIntOf(Long.MAX_VALUE)
private val LONG_MIN = bigIntOf(Long.MIN_VALUE)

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
        val side = wideSideReason(state, row.vars, row.coeffs, useLo, excludeIdx = -1, auxLit = null)
        return mergeReasons(premises, side) ?: emptyIntArray()
    }

    private fun enforce(row: RowTerms, state: PropagationState, premises: IntArray?): Boolean {
        if (premises == null || premises.size <= 1) {
            val ok = wideEnforceRow(
                state, row.vars, row.coeffs, row.op, row.bound,
                auxLit = premises?.firstOrNull(),
                explained = true,
            )
            if (!ok) state.propagatorFailures[this] = rowConflictReason(state, row, premises)
            return ok
        }
        return enforceWithPremises(row, state, premises)
    }

    @Suppress("ReturnCount")
    private fun enforceWithPremises(row: RowTerms, state: PropagationState, premises: IntArray): Boolean {
        val hasLower = row.op == LinearOp.GE || row.op == LinearOp.EQ
        val hasUpper = row.op == LinearOp.LE || row.op == LinearOp.EQ
        val n = row.vars.size
        val termLo = Array(n) { BIG_ZERO }
        val termHi = Array(n) { BIG_ZERO }
        var sumLo = BIG_ZERO
        var sumHi = BIG_ZERO
        for (i in 0 until n) {
            val d = state.intDomains[row.vars[i]]
            val c = row.coeffs[i]
            val a = c * bigIntOf(d.min)
            val b = c * bigIntOf(d.max)
            val lo = if (a <= b) a else b
            val hi = if (a <= b) b else a
            termLo[i] = lo
            termHi[i] = hi
            sumLo += lo
            sumHi += hi
        }
        if ((hasUpper && sumLo > row.bound) || (hasLower && sumHi < row.bound)) {
            state.propagatorFailures[this] = rowConflictReason(state, row, premises)
            return false
        }
        for (i in 0 until n) {
            val c = row.coeffs[i]
            if (c == BIG_ZERO) continue
            val v = row.vars[i]
            if (hasUpper) {
                val slack = row.bound - (sumLo - termLo[i])
                val ok = tightenFromSlack(state, row, i, v, c, slack, useLo = true, premises)
                if (!ok) {
                    state.propagatorFailures[this] = rowConflictReason(state, row, premises)
                    return false
                }
            }
            if (hasLower) {
                val needed = row.bound - (sumHi - termHi[i])
                val ok = tightenFromSlack(state, row, i, v, c, needed, useLo = false, premises)
                if (!ok) {
                    state.propagatorFailures[this] = rowConflictReason(state, row, premises)
                    return false
                }
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun tightenFromSlack(
        state: PropagationState,
        row: RowTerms,
        index: Int,
        variable: Int,
        coeff: BigInt,
        rhs: BigInt,
        useLo: Boolean,
        premises: IntArray,
    ): Boolean {
        val upper = useLo == (coeff > BIG_ZERO)
        val target = if (upper) floorDiv(rhs, coeff) else ceilDiv(rhs, coeff)
        if (upper) {
            if (target >= LONG_MAX) return true
            val bound = target.toLongExact()
            if (bound >= state.intDomains[variable].max) return true
            val ant = mergeReasons(premises, wideSideReason(state, row.vars, row.coeffs, useLo, index, auxLit = null))
            return state.tightenIntMax(variable, bound, ant)
        }
        if (target <= LONG_MIN) return true
        val bound = target.toLongExact()
        if (bound <= state.intDomains[variable].min) return true
        val ant = mergeReasons(premises, wideSideReason(state, row.vars, row.coeffs, useLo, index, auxLit = null))
        return state.tightenIntMin(variable, bound, ant)
    }

    private fun mergeReasons(first: IntArray?, second: IntArray?): IntArray? = when {
        first == null || first.isEmpty() -> second?.takeIf { it.isNotEmpty() }
        second == null || second.isEmpty() -> first
        else -> {
            val out = IntArrayList(first.size + second.size)
            for (lit in first) out.add(lit)
            for (lit in second) if (!out.contains(lit)) out.add(lit)
            out.toIntArray()
        }
    }

    private fun toRowTerms(row: LinearRow): RowTerms {
        val constants = row.constants as IntegralConstants
        val variables = IntArray(row.size) { Term.intVar(row.ref(it)) }
        val coefficients = Array(variables.size) { constants.exactCoeff(it) }
        return RowTerms(variables, coefficients, row.relation, constants.exactBound)
    }
}
