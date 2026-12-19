package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.explainLinearBound
import com.eignex.klause.factor.arithmetic.internals.integralQuotientOrNull
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.internals.unreachableEqualityReason
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator

internal class ImpliedLinearPropagator(
    val activatorLit: Int,
    val boolVars: IntArray,
    val intVars: IntArray,
    val coeffs: LongArray,
    val vars: IntArray,
    val op: LinearOp,
    val bound: Long,
) : Propagator {

    private val activatorVar: Int = Lit.variable(activatorLit)
    private val activeTruth: Boolean = Lit.isPositive(activatorLit)
    private val singleEq: Boolean = vars.size == 1 && op == LinearOp.EQ
    private val singleBinaryCmp: Boolean = vars.size == 1 && (op == LinearOp.EQ || op == LinearOp.NE)
    private val equalityTarget: Long? =
        if (singleBinaryCmp) integralQuotientOrNull(bound, coeffs[0]) else null

    // A single-term equality reads membership of its target so an interior hole falsifies the guard.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars).let {
        if (singleEq && equalityTarget != null) it + IntEvent.pack(vars[0], IntEvent.VALUE_REMOVED) else it
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainLinearBound(state, coeffs, vars, payload, atTrail, atLevel)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val active = state.boolValues[activatorVar] == activeTruth
        val extraLit = Lit.negate(activatorLit)
        if (singleEq && eqTargetUnreachable(state)) {
            return unreachableEqualityReason(state, vars[0], equalityTarget, extraLit.takeIf { active })
        }
        val range = linearSumRange(state, coeffs, vars)
        val side = if (active) settlingSideFalse(range[0], range[1]) else null
        return if (side != null) {
            collectLinearLiftedAntecedents(
                state,
                coeffs,
                vars,
                useLo = side.useLo,
                slack = side.slack,
                extraLit = extraLit,
                includeExtraLit = true,
            )
        } else {
            collectLinearTightenAntecedents(
                state, vars, excludeIdx = -1, extraLit = extraLit, includeExtraLit = active,
            )
        }
    }

    private class Side(val useLo: Boolean, val slack: Long)

    private fun settlingSideFalse(sumLo: Long, sumHi: Long): Side? {
        if (sumLo == Long.MIN_VALUE && sumHi == Long.MAX_VALUE) return null
        val b = bound
        return when (op) {
            LinearOp.LE -> if (sumLo > b) Side(useLo = true, slack = nonNegativeSlack(sumLo - b - 1)) else null

            LinearOp.GE -> if (sumHi < b) Side(useLo = false, slack = nonNegativeSlack(b - sumHi - 1)) else null

            LinearOp.EQ -> when {
                sumLo > b -> Side(useLo = true, slack = nonNegativeSlack(sumLo - b - 1))
                sumHi < b -> Side(useLo = false, slack = nonNegativeSlack(b - sumHi - 1))
                else -> null
            }

            LinearOp.NE -> null
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val guard = state.boolValues[activatorVar]
        if (guard != null && guard != activeTruth) return true
        propagateBinaryEquality(state, guard)?.let { return it }
        val range = linearSumRange(state, coeffs, vars)
        val sumLo = range[0]
        val sumHi = range[1]
        val bnd = bound
        val neverHolds = when (op) {
            LinearOp.LE -> sumLo > bnd
            LinearOp.GE -> sumHi < bnd
            LinearOp.EQ -> sumLo > bnd || sumHi < bnd
            LinearOp.NE -> sumLo == bnd && sumHi == bnd
        }
        if (neverHolds) {
            if (guard == activeTruth) return false
            val reason = settlingSideFalse(sumLo, sumHi)?.let {
                if (state.undoLogging && factorId >= 0 && state.currentLevel > 0) {
                    linearLazyReason(state, factorId, -1, it.useLo, it.slack, 0, false)
                } else {
                    collectLinearLiftedAntecedents(state, coeffs, vars, useLo = it.useLo, slack = it.slack)
                }
            } ?: state.composeIntVarAtomAntecedents(vars)
            return state.pinBool(activatorVar, !activeTruth, reason)
        }
        if (singleEq && eqTargetUnreachable(state)) {
            if (guard == activeTruth) return false
            return state.pinBool(activatorVar, !activeTruth, unreachableEqualityReason(state, vars[0], equalityTarget))
        }
        if (guard != activeTruth) return true
        return propagateLinearBounds(
            state, coeffs, vars, op, bnd,
            extraLit = Lit.negate(activatorLit),
            includeExtraLit = true,
            factorId = factorId,
        )
    }

    private fun propagateBinaryEquality(state: PropagationState, guard: Boolean?): Boolean? {
        if (!singleBinaryCmp) return null
        val target = equalityTarget?.takeIf { it in 0L..1L } ?: return null
        val variable = vars[0]
        val root = state.rootDomains[variable]
        if (root.min < 0L || root.max > 1L) return null
        state.work++
        val domain = state.intDomains[variable]
        if (domain.min == domain.max) {
            val holds = (domain.min == target) == (op == LinearOp.EQ)
            if (holds) return true
            if (guard == activeTruth) return false
            return state.pinBool(activatorVar, !activeTruth, state.composeIntVarAtomAntecedents(vars))
        }
        if (guard != activeTruth) return true
        val value = if (op == LinearOp.EQ) target else 1L - target
        val reason = intArrayOf(Lit.negate(activatorLit))
        return if (value == 1L) state.tightenIntMin(variable, value, reason) else {
            state.tightenIntMax(variable, value, reason)
        }
    }

    private fun eqTargetUnreachable(state: PropagationState): Boolean {
        if (coeffs[0] == 0L) return bound != 0L
        val value = equalityTarget ?: return true
        return value !in state.intDomains[vars[0]]
    }

    private companion object {
        fun nonNegativeSlack(value: Long): Long = if (value < 0L) 0L else value
    }
}
