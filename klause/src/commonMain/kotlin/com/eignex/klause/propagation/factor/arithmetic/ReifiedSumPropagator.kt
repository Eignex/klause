package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.propagation.factor.bool.internals.PbSumRange
import com.eignex.klause.propagation.factor.bool.internals.pbConflictAntecedents
import com.eignex.klause.propagation.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.propagation.factor.bool.internals.pbFeasible
import com.eignex.klause.propagation.factor.bool.internals.pbPinAntecedents
import com.eignex.klause.propagation.factor.bool.internals.pbReifiedPinAntecedents
import com.eignex.klause.propagation.factor.bool.internals.pbSumRange
import com.eignex.klause.propagation.factor.bool.internals.propagatePbBounds
import com.eignex.util.arrays.binarySearchInt

// `auxBoolVar ↔ (lower ≤ Σ coefficients(i)·literals(i) ≤ upper)` over sorted literals, where [PB_NO_LOWER] and
// [PB_NO_UPPER] leave a side open.
internal class ReifiedSumPropagator(
    val auxBoolVar: Int,
    val coefficients: LongConstList,
    val literals: IntArray,
    val lower: Long,
    val upper: Long,
) : Propagator {
    // While a lower bound is false the sum may only stay small, and with no negative weight only a true term
    // can raise it.
    private val falseWakesOnTrueTerms: Boolean =
        upper == PB_NO_UPPER && literals.indices.all { coefficients.at(it) >= 0L }

    internal fun wakesOnBoolPin(state: PropagationState, variable: Int): Boolean {
        if (!falseWakesOnTrueTerms || variable == auxBoolVar) return true
        state.work++
        if (state.boolValues[auxBoolVar] != false) return true
        state.work++
        val value = state.boolValues[variable] ?: return true
        state.work++
        return literals.binarySearchInt(Lit.make(variable, value)) >= 0
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxVal = state.boolValues[auxBoolVar]
        val auxLit = auxVal?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        fun outside(lower: Long, upper: Long) =
            pbConflictAntecedents(state, coefficients, literals, lower, upper, extraLit = auxLit)
        return when {
            auxVal == true -> outside(lower, upper)
            auxVal == false && upper == PB_NO_UPPER -> outside(PB_NO_LOWER, lower - 1L)
            auxVal == false && lower == PB_NO_LOWER -> outside(upper + 1L, PB_NO_UPPER)
            else -> pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = auxLit)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val range = pbSumRange(state, coefficients, literals)
        val alwaysHolds = range.lo >= lower && range.hi <= upper
        fun bounds(lower: Long, upper: Long, auxAntecedent: Int) =
            propagatePbBounds(state, coefficients, literals, lower, upper, range, auxAntecedent)
        return state.reifiedAuxTail(
            auxBoolVar,
            alwaysHolds,
            neverHolds = !pbFeasible(lower, upper, range.lo, range.hi),
            pinAntecedent = {
                pbReifiedPinAntecedents(
                    state, coefficients, literals, lower, upper, range, alwaysHolds, excludeVar = auxBoolVar,
                )
            },
            propagateTrue = { aux -> bounds(lower, upper, aux) },
            propagateFalse = { aux ->
                when {
                    upper == PB_NO_UPPER -> bounds(PB_NO_LOWER, lower - 1L, aux)
                    lower == PB_NO_LOWER -> bounds(upper + 1L, PB_NO_UPPER, aux)
                    else -> propagateOutside(state, range, aux)
                }
            },
        )
    }

    // Keeps the sum outside a range closed on both sides: a literal is forced once its other value leaves every
    // reachable sum inside.
    private fun propagateOutside(state: PropagationState, range: PbSumRange, auxAntecedent: Int): Boolean {
        if (range.lo + range.widest < lower || range.hi - range.widest > upper) return true
        var antecedents: IntArray? = null
        var explained = false
        for (i in literals.indices) {
            val w = coefficients.at(i)
            if (w == 0L) continue
            val v = Lit.variable(literals[i])
            if (state.boolValues[v] != null) continue
            val otherLo = range.lo - minOf(0L, w)
            val otherHi = range.hi - maxOf(0L, w)
            val trueOk = otherLo + w < lower || otherHi + w > upper
            val falseOk = otherLo < lower || otherHi > upper
            if (trueOk && falseOk) continue
            if (!explained) {
                antecedents = pbPinAntecedents(state, literals, excludeVar = -1, extraLit = auxAntecedent)
                explained = true
            }
            if (!state.pinBool(v, Lit.isPositive(literals[i]) == trueOk, antecedents)) return false
        }
        return true
    }
}
