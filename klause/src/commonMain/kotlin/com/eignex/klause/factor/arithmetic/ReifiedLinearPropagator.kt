package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.explainLinearBound
import com.eignex.klause.factor.arithmetic.internals.integralQuotientOrNull
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.predecessorOrNull
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.factor.arithmetic.internals.successorOrNull
import com.eignex.klause.factor.arithmetic.internals.unreachableEqualityReason
import com.eignex.klause.factor.arithmetic.internals.wideAlwaysHolds
import com.eignex.klause.factor.arithmetic.internals.wideEnforceRow
import com.eignex.klause.factor.arithmetic.internals.wideNeverHolds
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

internal class ReifiedLinearPropagator private constructor(
    val auxBoolVar: Int,
    val boolVars: IntArray,
    val intVars: IntArray,
    private val compactCoeffs: LongArray?,
    private val wideCoeffs: Array<BigInt>?,
    val vars: IntArray,
    val op: LinearOp,
    private val compactBound: Long,
    private val wideBound: BigInt?,
) : Propagator {

    constructor(
        auxBoolVar: Int,
        boolVars: IntArray,
        intVars: IntArray,
        coeffs: LongArray,
        vars: IntArray,
        op: LinearOp,
        bound: Long,
    ) : this(auxBoolVar, boolVars, intVars, coeffs, null, vars, op, bound, null)

    constructor(
        auxBoolVar: Int,
        boolVars: IntArray,
        intVars: IntArray,
        coeffs: Array<BigInt>,
        vars: IntArray,
        op: LinearOp,
        bound: BigInt,
    ) : this(auxBoolVar, boolVars, intVars, null, coeffs, vars, op, 0L, bound)

    val isWide: Boolean get() = compactCoeffs == null

    val coeffs: LongArray get() = checkNotNull(compactCoeffs) { "wide reified linear propagator has no Long coeffs" }

    val bound: Long
        get() {
            checkNotNull(compactCoeffs) { "wide reified linear propagator has no Long bound" }
            return compactBound
        }

    val wideCoeffsOrNull: Array<BigInt>? get() = wideCoeffs

    val exactBound: BigInt get() = wideBound ?: bigIntOf(compactBound)

    private val singleEquality = vars.size == 1 && (op == LinearOp.EQ || op == LinearOp.NE)
    private val equalityTarget: Long? = when {
        !singleEquality -> null
        compactCoeffs != null -> integralQuotientOrNull(compactBound, compactCoeffs[0])
        else -> integralQuotientOrNull(checkNotNull(wideBound), checkNotNull(wideCoeffs)[0])
    }

    // A single-term equality also reads membership of its target, including under negated reification.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars).let {
        if (singleEquality && equalityTarget != null) it + IntEvent.pack(vars[0], IntEvent.VALUE_REMOVED) else it
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainLinearBound(state, checkNotNull(compactCoeffs), vars, payload, atTrail, atLevel)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxValue = state.boolValues[auxBoolVar]
        val extraLit = auxValue?.let { Lit.make(auxBoolVar, !it) } ?: 0
        val includeExtraLit = auxValue != null
        if (singleEquality && eqTargetUnreachable(state)) {
            return unreachableEqualityReason(state, vars[0], equalityTarget, extraLit.takeIf { includeExtraLit })
        }
        val compact = compactCoeffs
        if (compact != null) {
            // With the indicator set, the conflict is the body (indicator true) or its negation (false) failing on
            // one side of the sum, which `settlingSide` names for the bounds as they stand.
            val range = linearSumRange(state, compact, vars)
            val side = auxValue?.let { settlingSide(range[0], range[1], holds = !it) }
            return if (side != null) {
                collectLinearLiftedAntecedents(
                    state,
                    compact,
                    vars,
                    useLo = side.useLo,
                    slack = side.slack,
                    extraLit = extraLit,
                    includeExtraLit = true,
                )
            } else {
                collectLinearTightenAntecedents(
                    state, vars, excludeIdx = -1, extraLit = extraLit, includeExtraLit = includeExtraLit,
                )
            }
        }
        val wide = checkNotNull(wideCoeffs)
        val exact = checkNotNull(wideBound)
        val (sumLo, sumHi) = wideSumRange(state, vars, wide)
        val side = auxValue?.let { wideSettlingSide(op, sumLo, sumHi, exact, holds = !it) }
        return if (side != null) {
            wideSideReason(state, vars, wide, side, -1, if (includeExtraLit) extraLit else null)
        } else {
            collectLinearTightenAntecedents(
                state, vars, excludeIdx = -1, extraLit = extraLit, includeExtraLit = includeExtraLit,
            )
        }
    }

    private class Side(val useLo: Boolean, val slack: Long)

    // Null when no single side settles the body: an equality always holding, a disequality never holding, or an
    // overflowed range.
    private fun settlingSide(sumLo: Long, sumHi: Long, holds: Boolean): Side? {
        if (sumLo == Long.MIN_VALUE && sumHi == Long.MAX_VALUE) return null
        val b = compactBound
        return if (holds) {
            when (op) {
                LinearOp.LE -> if (sumHi <= b) Side(useLo = false, slack = b - sumHi) else null

                LinearOp.GE -> if (sumLo >= b) Side(useLo = true, slack = sumLo - b) else null

                LinearOp.NE -> when {
                    sumHi < b -> Side(useLo = false, slack = b - 1 - sumHi)
                    sumLo > b -> Side(useLo = true, slack = sumLo - b - 1)
                    else -> null
                }

                LinearOp.EQ -> null
            }
        } else {
            when (op) {
                LinearOp.LE -> if (sumLo > b) Side(useLo = true, slack = sumLo - b - 1) else null

                LinearOp.GE -> if (sumHi < b) Side(useLo = false, slack = b - sumHi - 1) else null

                LinearOp.EQ -> when {
                    sumLo > b -> Side(useLo = true, slack = sumLo - b - 1)
                    sumHi < b -> Side(useLo = false, slack = b - sumHi - 1)
                    else -> null
                }

                LinearOp.NE -> null
            }
        }
    }

    // True for the lower end, false for the upper; null when only both ends together settle the body.
    private fun wideSettlingSide(op: LinearOp, sumLo: BigInt, sumHi: BigInt, bound: BigInt, holds: Boolean): Boolean? =
        when (op) {
            LinearOp.LE -> if (holds) false else true

            LinearOp.GE -> if (holds) true else false

            LinearOp.EQ -> if (holds) {
                null
            } else if (sumLo > bound) {
                true
            } else if (sumHi < bound) {
                false
            } else {
                null
            }

            LinearOp.NE -> if (holds) {
                if (sumLo > bound) {
                    true
                } else if (sumHi < bound) {
                    false
                } else {
                    null
                }
            } else {
                null
            }
        }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val compact = compactCoeffs
        return if (compact != null) propagateCompact(state, factorId, compact) else propagateWide(state)
    }

    private fun propagateCompact(state: PropagationState, factorId: Int, compact: LongArray): Boolean {
        propagateBinaryEquality(state)?.let { return it }
        val range = linearSumRange(state, compact, vars)
        val sumLo = range[0]
        val sumHi = range[1]
        val bnd = compactBound
        val alwaysHolds = when (op) {
            LinearOp.LE -> sumHi <= bnd
            LinearOp.GE -> sumLo >= bnd
            LinearOp.EQ -> sumLo == bnd && sumHi == bnd
            LinearOp.NE -> sumHi < bnd || sumLo > bnd
        }
        val neverHolds = when (op) {
            LinearOp.LE -> sumLo > bnd
            LinearOp.GE -> sumHi < bnd
            LinearOp.EQ -> sumLo > bnd || sumHi < bnd
            LinearOp.NE -> sumLo == bnd && sumHi == bnd
        }
        // Every implied int tightening carries the aux's pin as an extra antecedent: the pin selected the
        // body direction, so any later conflict must trace back through it.
        return state.reifiedAuxTail(
            auxBoolVar,
            alwaysHolds,
            neverHolds,
            // Pinning the indicator rests on the side of the sum that settles the body, lifted by its slack.
            pinAntecedent = {
                settlingSide(sumLo, sumHi, holds = alwaysHolds)?.let {
                    if (state.undoLogging && factorId >= 0 && state.currentLevel > 0) {
                        linearLazyReason(state, factorId, -1, it.useLo, it.slack, 0, false)
                    } else {
                        collectLinearLiftedAntecedents(state, compact, vars, useLo = it.useLo, slack = it.slack)
                    }
                } ?: state.composeIntVarAtomAntecedents(vars)
            },
            extraPin = { extraTargetPin(state) },
            propagateTrue = { a ->
                propagateLinearBounds(state, compact, vars, op, bnd, a, includeExtraLit = true, factorId = factorId)
            },
            propagateFalse = { a ->
                when (op) {
                    LinearOp.LE -> successorOrNull(bnd)?.let {
                        propagateLinearBounds(state, compact, vars, LinearOp.GE, it, a, true, factorId)
                    } ?: false

                    LinearOp.GE -> predecessorOrNull(bnd)?.let {
                        propagateLinearBounds(state, compact, vars, LinearOp.LE, it, a, true, factorId)
                    } ?: false

                    LinearOp.EQ -> propagateLinearBounds(state, compact, vars, LinearOp.NE, bnd, a, true, factorId)

                    LinearOp.NE -> propagateLinearBounds(state, compact, vars, LinearOp.EQ, bnd, a, true, factorId)
                }
            },
        )
    }

    private fun propagateWide(state: PropagationState): Boolean {
        val wide = checkNotNull(wideCoeffs)
        val exact = checkNotNull(wideBound)
        val (sumLo, sumHi) = wideSumRange(state, vars, wide)
        val always = wideAlwaysHolds(op, sumLo, sumHi, exact)
        val never = wideNeverHolds(op, sumLo, sumHi, exact)
        return state.reifiedAuxTail(
            auxBoolVar,
            always,
            never,
            pinAntecedent = {
                val (lo, hi) = wideSumRange(state, vars, wide)
                when (val side = wideSettlingSide(op, lo, hi, exact, holds = always)) {
                    null -> state.composeIntVarAtomAntecedents(vars)
                    else -> wideSideReason(state, vars, wide, side, -1, null)
                }
            },
            extraPin = { extraTargetPin(state) },
            propagateTrue = { a -> wideEnforceRow(state, vars, wide, op, exact, a) },
            propagateFalse = { a ->
                when (op) {
                    LinearOp.LE -> wideEnforceRow(state, vars, wide, LinearOp.GE, exact + BIG_ONE, a)
                    LinearOp.GE -> wideEnforceRow(state, vars, wide, LinearOp.LE, exact - BIG_ONE, a)
                    LinearOp.EQ -> wideEnforceRow(state, vars, wide, LinearOp.NE, exact, a)
                    LinearOp.NE -> wideEnforceRow(state, vars, wide, LinearOp.EQ, exact, a)
                }
            },
        )
    }

    // Target absence decides EQ and NE even when the interval still straddles the target.
    private fun extraTargetPin(state: PropagationState): Boolean? =
        if (singleEquality && eqTargetUnreachable(state)) {
            state.pinBool(auxBoolVar, op == LinearOp.NE, unreachableEqualityReason(state, vars[0], equalityTarget))
        } else {
            null
        }

    private fun propagateBinaryEquality(state: PropagationState): Boolean? {
        if (!singleEquality) return null
        val target = equalityTarget?.takeIf { it in 0L..1L } ?: return null
        val variable = vars[0]
        val root = state.rootDomains[variable]
        if (root.min < 0L || root.max > 1L) return null
        state.work++
        val domain = state.intDomains[variable]
        if (domain.min == domain.max) {
            val holds = (domain.min == target) == (op == LinearOp.EQ)
            return state.boolValues[auxBoolVar] == holds ||
                state.pinBool(auxBoolVar, holds, state.composeIntVarAtomAntecedents(vars))
        }
        val indicator = state.boolValues[auxBoolVar] ?: return true
        val value = if (indicator == (op == LinearOp.EQ)) target else 1L - target
        val reason = intArrayOf(Lit.make(auxBoolVar, !indicator))
        return if (value == 1L) state.tightenIntMin(variable, value, reason) else {
            state.tightenIntMax(variable, value, reason)
        }
    }

    private fun eqTargetUnreachable(state: PropagationState): Boolean {
        val compact = compactCoeffs
        if (compact != null) {
            if (compact[0] == 0L) return compactBound != 0L
        } else if (checkNotNull(wideCoeffs)[0] == BIG_ZERO) {
            return checkNotNull(wideBound) != BIG_ZERO
        }
        val value = equalityTarget ?: return true
        return value !in state.intDomains[vars[0]]
    }
}
