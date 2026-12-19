package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.factor.bool.internals.pbConflictAntecedents
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.factor.bool.internals.pbPinAntecedents
import com.eignex.klause.factor.bool.internals.pbReifiedPinAntecedents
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

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxVal = state.boolValues[auxBoolVar]
        val auxLit = auxVal?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        val falseIneq = if (auxVal == false) falseForm(op, bound) as? FalseForm.Inequality else null
        return when {
            auxVal == true -> pbConflictAntecedents(state, coefficients, literals, op, bound, extraLit = auxLit)
            falseIneq != null -> pbConflictAntecedents(
                state, coefficients, literals, falseIneq.op, falseIneq.bound, extraLit = auxLit,
            )
            else -> pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = auxLit)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val range = pbSumRange(state, coefficients, literals)
        val sumLo = range.lo
        val sumHi = range.hi
        val bnd = bound
        val alwaysHolds = when (op) {
            PbOp.LE -> sumHi <= bnd
            PbOp.GE -> sumLo >= bnd
            PbOp.EQ -> sumLo == bnd && sumHi == bnd
        }
        val neverHolds = when (op) {
            PbOp.LE -> sumLo > bnd
            PbOp.GE -> sumHi < bnd
            PbOp.EQ -> sumLo > bnd || sumHi < bnd
        }
        return state.reifiedAuxTail(
            auxBoolVar,
            alwaysHolds,
            neverHolds,
            pinAntecedent = {
                pbReifiedPinAntecedents(
                    state, coefficients, literals, op, bnd, sumLo, sumHi, alwaysHolds, excludeVar = auxBoolVar,
                )
            },
            propagateTrue = { a -> propagatePbBounds(state, coefficients, literals, op, bnd, extraLit = a) },
            propagateFalse = { a ->
                when (val falseForm = falseForm(op, bnd)) {
                    null -> false

                    is FalseForm.Inequality ->
                        propagatePbBounds(state, coefficients, literals, falseForm.op, falseForm.bound, extraLit = a)

                    FalseForm.NotEqual -> propagatePbNotEqual(state, range.lo, range.hi, extraLit = a)
                }
            },
        )
    }

    private fun falseForm(op: PbOp, bound: Long): FalseForm? = when (op) {
        PbOp.LE -> if (bound == Long.MAX_VALUE) null else FalseForm.Inequality(PbOp.GE, bound + 1L)
        PbOp.GE -> if (bound == Long.MIN_VALUE) null else FalseForm.Inequality(PbOp.LE, bound - 1L)
        PbOp.EQ -> FalseForm.NotEqual
    }

    private sealed interface FalseForm {
        data class Inequality(val op: PbOp, val bound: Long) : FalseForm

        data object NotEqual : FalseForm
    }

    private fun propagatePbNotEqual(
        state: PropagationState,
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
}
