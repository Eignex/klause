package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.integralQuotientOrNull
import com.eignex.klause.factor.arithmetic.internals.unreachableEqualityReason
import com.eignex.klause.factor.arithmetic.internals.wideEnforceRow
import com.eignex.klause.factor.arithmetic.internals.wideNeverHolds
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo

// Exact BigInt counterpart of ImpliedLinearPropagator; wide values never reach domains, trail or LP.
internal class WideImpliedLinearPropagator(
    val activatorLit: Int,
    val boolVars: IntArray,
    val intVars: IntArray,
    val coeffs: Array<BigInt>,
    val vars: IntArray,
    val op: LinearOp,
    val bound: BigInt,
) : Propagator {

    private val activatorVar: Int = Lit.variable(activatorLit)
    private val activeTruth: Boolean = Lit.isPositive(activatorLit)
    private val singleEq: Boolean = vars.size == 1 && op == LinearOp.EQ
    private val equalityTarget: Long? =
        if (singleEq) integralQuotientOrNull(bound, coeffs[0]) else null

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars).let {
        if (singleEq && equalityTarget != null) it + IntEvent.pack(vars[0], IntEvent.VALUE_REMOVED) else it
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val active = state.boolValues[activatorVar] == activeTruth
        val extraLit = Lit.negate(activatorLit)
        if (singleEq && eqTargetUnreachable(state)) {
            return unreachableEqualityReason(state, vars[0], equalityTarget, extraLit.takeIf { active })
        }
        val (sumLo, sumHi) = wideSumRange(state, vars, coeffs)
        val side = if (active) wideSettlingSideFalse(sumLo, sumHi) else null
        return if (side != null) {
            wideSideReason(state, vars, coeffs, side, -1, extraLit)
        } else {
            collectLinearTightenAntecedents(
                state, vars, excludeIdx = -1, extraLit = extraLit, includeExtraLit = active,
            )
        }
    }

    private fun wideSettlingSideFalse(sumLo: BigInt, sumHi: BigInt): Boolean? = when (op) {
        LinearOp.LE -> if (sumLo > bound) true else null

        LinearOp.GE -> if (sumHi < bound) false else null

        LinearOp.EQ -> when {
            sumLo > bound -> true
            sumHi < bound -> false
            else -> null
        }

        LinearOp.NE -> null
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val guard = state.boolValues[activatorVar]
        if (guard != null && guard != activeTruth) return true
        val (sumLo, sumHi) = wideSumRange(state, vars, coeffs)
        if (wideNeverHolds(op, sumLo, sumHi, bound)) {
            if (guard == activeTruth) return false
            val side = wideSettlingSideFalse(sumLo, sumHi)
            val reason = if (side == null) state.composeIntVarAtomAntecedents(vars)
            else wideSideReason(state, vars, coeffs, side, -1, null)
            return state.pinBool(activatorVar, !activeTruth, reason)
        }
        if (singleEq && eqTargetUnreachable(state)) {
            if (guard == activeTruth) return false
            return state.pinBool(activatorVar, !activeTruth, unreachableEqualityReason(state, vars[0], equalityTarget))
        }
        if (guard != activeTruth) return true
        return wideEnforceRow(state, vars, coeffs, op, bound, Lit.negate(activatorLit))
    }

    private fun eqTargetUnreachable(state: PropagationState): Boolean {
        if (coeffs[0] == BIG_ZERO) return bound != BIG_ZERO
        val value = equalityTarget ?: return true
        return value !in state.intDomains[vars[0]]
    }
}
