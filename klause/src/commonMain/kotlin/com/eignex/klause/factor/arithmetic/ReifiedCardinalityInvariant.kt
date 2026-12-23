package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.signedFlipDelta
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move.BoolFlip
import com.eignex.klause.localsearch.MoveSink

internal class ReifiedCardinalityInvariant(
    auxBoolVar: Int,
    distinct: IntArray,
    weights: LongConstList,
    private val min: Int,
    private val max: Int,
    boolVars: IntArray,
) : ReifiedSumInvariant(auxBoolVar, weights, distinct, boolVars) {

    override fun holds(sum: Long): Boolean = sum >= min && sum <= max

    override fun distance(sum: Long): Long = maxOf(min - sum, sum - max, 0L)

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val aux = state.assignment.boolValue(auxBoolVar)
        val n = state.longPayload[factorId]
        if (aux == holds(n)) return
        sink.addBoolFlip(auxBoolVar)
        val auxFlip = BoolFlip(auxBoolVar)
        val wantInRange = aux
        val auxDelta = signedFlipDelta(state, signedByVar, auxBoolVar, current = true)
        for (v in boolVars) {
            if (v == auxBoolVar) continue
            val delta = signedFlipDelta(state, signedByVar, v, current = true)
            val newN = n + delta
            if (wantInRange == holds(newN)) sink.addBoolFlip(v)
            if (wantInRange != holds(newN + auxDelta)) sink.addCompound(listOf(auxFlip, BoolFlip(v)))
        }
    }
}
