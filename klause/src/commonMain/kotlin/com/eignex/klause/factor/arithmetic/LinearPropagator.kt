package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearDirAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearLiftedAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.propagateLinearBounds
import com.eignex.klause.factor.arithmetic.internals.wideEnforceRow
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo

internal class LinearPropagator private constructor(
    boolVars: IntArray,
    intVars: IntArray,
    body: LinearRowBody,
    private val termIndex: IntArray?,
) : LinearRowPropagator(boolVars, intVars, body) {

    // A delegate over part of a row passes each term's index in that row as `termIndex`: its lazy reasons name terms
    // by it, so only the row's own factor explains them.
    constructor(
        boolVars: IntArray,
        intVars: IntArray,
        coeffs: LongArray,
        vars: IntArray,
        op: LinearOp,
        bound: Long,
        termIndex: IntArray? = null,
    ) : this(boolVars, intVars, LinearRowBody(coeffs, vars, op, bound), termIndex)

    constructor(
        intVars: IntArray,
        vars: IntArray,
        coeffs: Array<BigInt>,
        op: LinearOp,
        bound: BigInt,
    ) : this(emptyIntArray(), intVars, LinearRowBody(coeffs, vars, op, bound), null)

    fun exactCoeff(k: Int): BigInt = wideCoeffsOrNull?.get(k) ?: bigIntOf(checkNotNull(compactCoeffs)[k])

    // Propagation reads only bounds, so interior VALUE_REMOVED wakes are skipped. Terms are coalesced,
    // so each variable is watched once.
    override val initialIntEventWatches: IntArray = IntArray(vars.size * 2).also { out ->
        var w = 0
        for (v in vars) {
            out[w++] = IntEvent.pack(v, IntEvent.LB_RAISED)
            out[w++] = IntEvent.pack(v, IntEvent.UB_LOWERED)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val compact = compactCoeffs
        return if (compact != null) {
            propagateLinearBounds(state, compact, vars, op, compactBound, factorId = factorId, termIndex = termIndex)
        } else {
            wideEnforceRow(state, vars, checkNotNull(wideCoeffsOrNull), op, checkNotNull(wideBound), auxLit = null)
        }
    }

    // Exactly one sum extreme breaches `bound`, so citing only that side's bounds, weakened by the excess,
    // gives a sharper nogood. NE needs both bounds of every variable.
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        if (op == LinearOp.NE) return collectLinearTightenAntecedents(state, vars, excludeIdx = -1, extraLit = 0)
        val compact = compactCoeffs
        if (compact != null) {
            val range = linearSumRange(state, compact, vars) // [sumLo, sumHi]
            if (range[0] == Long.MIN_VALUE && range[1] == Long.MAX_VALUE) {
                // Overflow hides the breaching side, so cite both sides of every variable.
                return collectLinearTightenAntecedents(state, vars, excludeIdx = -1, extraLit = 0)
            }
            val useLo = when (op) {
                LinearOp.LE -> true
                LinearOp.GE -> false
                else -> range[0] > compactBound
            }
            val slack = if (useLo) range[0] - compactBound - 1 else compactBound - range[1] - 1
            return if (slack < 0) {
                collectLinearDirAntecedents(state, compact, vars, excludeIdx = -1, extraLit = 0, useLo = useLo)
            } else {
                collectLinearLiftedAntecedents(state, compact, vars, useLo, slack)
            }
        }
        val wide = checkNotNull(wideCoeffsOrNull)
        val exact = checkNotNull(wideBound)
        val (sumLo, sumHi) = wideSumRange(state, vars, wide)
        val useLo = when (op) {
            LinearOp.LE -> true
            LinearOp.GE -> false
            else -> sumLo > exact
        }
        if (!useLo && op == LinearOp.EQ && sumHi >= exact) return collectLinearTightenAntecedents(state, vars, -1, 0)
        return wideSideReason(state, vars, wide, useLo, -1, null)
    }
}
