package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.ExactBooleanSum
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.factor.bool.internals.pbPinAntecedents
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.compareTo

internal class ExactPseudoBooleanPropagator(
    val constants: IntegralConstants,
    val literals: IntArray,
    val op: PbOp,
    val auxBoolVar: Int = -1,
) : Propagator {
    private val body = ExactBooleanSum(constants, literals)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val lo = ExactIntSum()
        val hi = ExactIntSum()
        val lc = body.longCoeffs
        if (lc != null) {
            for (k in body.vars.indices) {
                val coefficient = lc[k]
                when (state.boolValues[body.vars[k]]) {
                    true -> {
                        lo.add(coefficient)
                        hi.add(coefficient)
                    }

                    false -> Unit

                    null -> if (coefficient < 0L) lo.add(coefficient) else hi.add(coefficient)
                }
            }
        } else {
            for (k in body.vars.indices) {
                val coefficient = body.coeffs[k]
                when (state.boolValues[body.vars[k]]) {
                    true -> {
                        lo.add(coefficient)
                        hi.add(coefficient)
                    }

                    false -> Unit

                    null -> if (coefficient < BIG_ZERO) lo.add(coefficient) else hi.add(coefficient)
                }
            }
        }
        if (auxBoolVar >= 0 && state.boolValues[auxBoolVar] == null) {
            val positive = possible(lo, hi, true)
            val negative = possible(lo, hi, false)
            if (!positive || !negative) {
                val reason = pbPinAntecedents(state, literals, auxBoolVar, Lit.NONE)
                return state.pinBool(auxBoolVar, positive, reason)
            }
            return true
        }
        val wanted = if (auxBoolVar < 0) true else state.boolValues[auxBoolVar] ?: return true
        if (!possible(lo, hi, wanted)) return false
        val auxReason = if (auxBoolVar < 0) Lit.NONE else Lit.make(auxBoolVar, !wanted)
        val withoutLo = ExactIntSum()
        val withoutHi = ExactIntSum()
        val trueLo = ExactIntSum()
        val trueHi = ExactIntSum()
        for (k in body.vars.indices) {
            val variable = body.vars[k]
            if (state.boolValues[variable] != null) continue
            withoutLo.copyFrom(lo)
            withoutHi.copyFrom(hi)
            if (lc != null) {
                val coefficient = lc[k]
                if (coefficient < 0L) withoutLo.subtract(coefficient) else withoutHi.subtract(coefficient)
                trueLo.copyFrom(withoutLo)
                trueHi.copyFrom(withoutHi)
                trueLo.add(coefficient)
                trueHi.add(coefficient)
            } else {
                val coefficient = body.coeffs[k]
                if (coefficient < BIG_ZERO) withoutLo.subtract(coefficient) else withoutHi.subtract(coefficient)
                trueLo.copyFrom(withoutLo)
                trueHi.copyFrom(withoutHi)
                trueLo.add(coefficient)
                trueHi.add(coefficient)
            }
            val falseOk = possible(withoutLo, withoutHi, wanted)
            val trueOk = possible(trueLo, trueHi, wanted)
            if (!falseOk && !trueOk) return false
            if (falseOk == trueOk) continue
            val reason = pbPinAntecedents(state, literals, variable, auxReason)
            if (!state.pinBool(variable, trueOk, reason)) return false
        }
        return true
    }

    private fun possible(lo: ExactIntSum, hi: ExactIntSum, truth: Boolean): Boolean {
        val loCmp = if (body.longCoeffs != null) lo.compareTo(body.longBound) else lo.compareTo(body.bound)
        val hiCmp = if (body.longCoeffs != null) hi.compareTo(body.longBound) else hi.compareTo(body.bound)
        return if (truth) {
            when (op) {
                PbOp.LE -> loCmp <= 0
                PbOp.GE -> hiCmp >= 0
                PbOp.EQ -> loCmp <= 0 && hiCmp >= 0
            }
        } else {
            when (op) {
                PbOp.LE -> hiCmp > 0
                PbOp.GE -> loCmp < 0
                PbOp.EQ -> loCmp != 0 || hiCmp != 0
            }
        }
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxReason = if (auxBoolVar < 0) Lit.NONE else
            state.boolValues[auxBoolVar]?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        return pbFalseFormAntecedents(state, literals, -1, auxReason)
    }
}
