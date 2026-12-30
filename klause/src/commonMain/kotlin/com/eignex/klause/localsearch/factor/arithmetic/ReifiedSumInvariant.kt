package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.bool.internals.buildSignedWeightByVar
import com.eignex.klause.localsearch.factor.bool.internals.rangeDistance
import com.eignex.klause.localsearch.factor.bool.internals.reifiedDegree
import com.eignex.klause.localsearch.factor.bool.internals.signedFlipDelta
import com.eignex.klause.localsearch.factor.bool.internals.updateBreakMake
import com.eignex.klause.localsearch.factor.bool.internals.weightedTrueSum
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.util.collections.IntLongMap

// `auxBoolVar ↔ (lower ≤ Σ weights(i)·literals(i) ≤ upper)` with the weighted sum as the payload. The extreme
// `Long` values leave a side open.
internal class ReifiedSumInvariant(
    private val auxBoolVar: Int,
    private val weights: LongConstList,
    private val literals: IntArray,
    private val lower: Long,
    private val upper: Long,
    private val boolVars: IntArray,
) : Invariant {

    private val signedByVar: IntLongMap = buildSignedWeightByVar(weights, literals)

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    private fun holds(sum: Long): Boolean = sum in lower..upper

    private fun distance(sum: Long): Long = rangeDistance(sum, lower, upper)

    private fun degree(sum: Long, aux: Boolean, softCap: Int): Int =
        reifiedDegree(aux, holds(sum)) { compressViolation(distance(sum), softCap) }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.longPayload[factorId] = weightedTrueSum(state, weights, literals)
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

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        state.longPayload[factorId] += signedFlipDelta(state, signedByVar, boolVar, current = false)
    }

    // A flip that brings the sum no further from where the auxiliary variable wants it stands alone. Any other
    // flip needs the auxiliary variable to change sides with it.
    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val wantHolds = state.assignment.boolValue(auxBoolVar)
        val sum = state.longPayload[factorId]
        if (wantHolds == holds(sum)) return
        sink.addBoolFlip(auxBoolVar)
        val current = distance(sum)
        forEachRepairIndex(state, literals.size) { i ->
            val v = Lit.variable(literals[i])
            if (v == auxBoolVar) return@forEachRepairIndex
            val moved = distance(sum + signedFlipDelta(state, signedByVar, v, current = true))
            if (if (wantHolds) moved <= current else moved >= current) {
                sink.addBoolFlip(v)
            } else {
                sink.addBoolPair(auxBoolVar, v)
            }
        }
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
