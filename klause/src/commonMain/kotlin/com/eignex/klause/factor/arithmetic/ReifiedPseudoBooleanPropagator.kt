package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.factor.bool.internals.pbPinAntecedents
import com.eignex.klause.factor.bool.internals.pbSumRange
import com.eignex.klause.factor.bool.internals.propagatePbBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator

internal class ReifiedPseudoBooleanPropagator(
    val auxBoolVar: Int,
    val coefficients: LongConstList,
    val literals: IntArray,
    val op: PbOp,
    val bound: Long,
) : Propagator {
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        reifiedPbConflictReason(state, auxBoolVar, literals)

    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        propagateReifiedPb(state, auxBoolVar, coefficients, literals, op, bound)
}

internal object IndexedReifiedPseudoBooleanPropagator : Propagator {
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val source = state.problem.factors[factorId] as ReifiedPseudoBoolean
        return reifiedPbConflictReason(state, source.auxBoolVar, source.literals)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val source = state.problem.factors[factorId] as ReifiedPseudoBoolean
        val words = checkNotNull(source.integerConstants)
        return propagateReifiedPb(state, source.auxBoolVar, words.coefficients, source.literals, source.op, words.bound)
    }
}

private fun reifiedPbConflictReason(state: PropagationState, auxBoolVar: Int, literals: IntArray): IntArray? {
    val auxLit = state.boolValues[auxBoolVar]?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
    return pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = auxLit)
}

private fun propagateReifiedPb(
    state: PropagationState,
    auxBoolVar: Int,
    coefficients: LongConstList,
    literals: IntArray,
    op: PbOp,
    bound: Long,
): Boolean {
    val range = pbSumRange(state, coefficients, literals)
    val sumLo = range.lo
    val sumHi = range.hi
    val alwaysHolds = when (op) {
        PbOp.LE -> sumHi <= bound
        PbOp.GE -> sumLo >= bound
        PbOp.EQ -> sumLo == bound && sumHi == bound
    }
    val neverHolds = when (op) {
        PbOp.LE -> sumLo > bound
        PbOp.GE -> sumHi < bound
        PbOp.EQ -> sumLo > bound || sumHi < bound
    }
    return state.reifiedAuxTail(
        auxBoolVar,
        alwaysHolds,
        neverHolds,
        pinAntecedent = { pbPinAntecedents(state, literals, excludeVar = auxBoolVar, extraLit = Lit.NONE) },
        propagateTrue = { a -> propagatePbBounds(state, coefficients, literals, op, bound, extraLit = a) },
        propagateFalse = { a ->
            when (op) {
                PbOp.LE -> bound < Long.MAX_VALUE &&
                    propagatePbBounds(state, coefficients, literals, PbOp.GE, bound + 1L, extraLit = a)

                PbOp.GE -> bound > Long.MIN_VALUE &&
                    propagatePbBounds(state, coefficients, literals, PbOp.LE, bound - 1L, extraLit = a)

                PbOp.EQ -> propagatePbNotEqual(state, coefficients, literals, bound, sumLo, sumHi, extraLit = a)
            }
        },
    )
}

private fun propagatePbNotEqual(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    bound: Long,
    sumLo: Long,
    sumHi: Long,
    extraLit: Int,
): Boolean {
    if (sumLo == bound && sumHi == bound) return false
    for (i in literals.indices) {
        val w = coefficients.at(i)
        if (w == 0L) continue
        val v = Lit.variable(literals[i])
        if (state.boolValues[v] != null) continue
        val otherLo = sumLo - minOf(0L, w)
        val otherHi = sumHi - maxOf(0L, w)
        val trueOk = !(otherLo + w == bound && otherHi + w == bound)
        val falseOk = !(otherLo == bound && otherHi == bound)
        if (!trueOk && !falseOk) return false
        if (!trueOk) {
            val ant = pbPinAntecedents(state, literals, excludeVar = v, extraLit = extraLit)
            if (!state.pinBool(v, !Lit.isPositive(literals[i]), ant)) return false
        } else if (!falseOk) {
            val ant = pbPinAntecedents(state, literals, excludeVar = v, extraLit = extraLit)
            if (!state.pinBool(v, Lit.isPositive(literals[i]), ant)) return false
        }
    }
    return true
}
