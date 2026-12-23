package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.buildSignedWeightByVar
import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.bool.internals.signedFlipDelta
import com.eignex.klause.factor.bool.internals.updateBreakMake
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.util.collections.IntLongMap

// `auxBoolVar ↔ holds(Σ weights(i)·literals(i))` with the weighted sum as the payload. `exclude` names a variable
// whose flips leave the sum alone.
internal abstract class ReifiedSumInvariant(
    protected val auxBoolVar: Int,
    private val weights: LongConstList,
    protected val literals: IntArray,
    protected val boolVars: IntArray,
    exclude: Int = -1,
) : Invariant {

    protected val signedByVar: IntLongMap = buildSignedWeightByVar(weights, literals, exclude)

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    protected abstract fun holds(sum: Long): Boolean

    // How far `sum` lies from holding, 0 when it holds.
    protected abstract fun distance(sum: Long): Long

    private fun degree(sum: Long, aux: Boolean, softCap: Int): Int =
        reifiedDegree(aux, holds(sum)) { compressViolation(distance(sum), softCap) }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var sum = 0L
        for (i in literals.indices) {
            if (Lit.evaluate(literals[i], state.assignment.boolValue(Lit.variable(literals[i])))) sum += weights.at(i)
        }
        state.longPayload[factorId] = sum
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        state.assignment.boolValue(auxBoolVar) != holds(state.longPayload[factorId])

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degree(state.longPayload[factorId], state.assignment.boolValue(auxBoolVar), state.violationSoftCap)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val sum = state.longPayload[factorId]
        val cap = state.violationSoftCap
        val change = signedFlipDelta(state, signedByVar, boolVar, current = true)
        return degree(sum + change, aux != (boolVar == auxBoolVar), cap) - degree(sum, aux, cap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val oldSum = state.longPayload[factorId]
        val newSum = oldSum + signedFlipDelta(state, signedByVar, boolVar, current = false)
        state.longPayload[factorId] = newSum
        val aux = state.assignment.boolValue(auxBoolVar)
        val cap = state.violationSoftCap
        return degree(newSum, aux, cap) - degree(oldSum, aux != (boolVar == auxBoolVar), cap)
    }

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val auxFlipped = flippedVar == auxBoolVar
        if (!auxFlipped && signedByVar[flippedVar] == 0L) return
        val newSum = state.longPayload[factorId]
        val oldSum = newSum - signedFlipDelta(state, signedByVar, flippedVar, current = false)
        val newAux = state.assignment.boolValue(auxBoolVar)
        val oldAux = newAux != auxFlipped
        val cap = state.violationSoftCap
        val oldDegree = degree(oldSum, oldAux, cap)
        val newDegree = degree(newSum, newAux, cap)
        for (u in boolVars) {
            val signed = signedByVar[u]
            val togglesAux = u == auxBoolVar
            if (signed == 0L && !togglesAux) continue
            val post = state.assignment.boolValue(u)
            val pre = post != (u == flippedVar)
            state.updateBreakMake(
                u,
                degree(oldSum + if (pre) -signed else signed, oldAux != togglesAux, cap) - oldDegree,
                degree(newSum + if (post) -signed else signed, newAux != togglesAux, cap) - newDegree,
            )
        }
    }
}
