package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.pbDistance
import com.eignex.klause.factor.bool.internals.pbHolds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConsts
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.model.PbOp
import com.eignex.klause.solution.Move.BoolFlip

internal class ReifiedPseudoBooleanInvariant(
    auxBoolVar: Int,
    private val weights: LongArray,
    literals: IntArray,
    private val op: PbOp,
    private val bound: Long,
    boolVars: IntArray,
) : ReifiedSumInvariant(auxBoolVar, LongConsts(weights), literals, boolVars, exclude = auxBoolVar) {

    override fun holds(sum: Long): Boolean = pbHolds(sum, op, bound)

    override fun distance(sum: Long): Long = pbDistance(sum, op, bound)

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val aux = state.assignment.boolValue(auxBoolVar)
        val sum = state.longPayload[factorId]
        if (aux == holds(sum)) return
        sink.addBoolFlip(auxBoolVar)
        val auxFlip = BoolFlip(auxBoolVar)
        val wantHolds = aux
        val curDist = distance(sum)
        forEachRepairIndex(state, literals.size) { i ->
            val lit = literals[i]
            val v = Lit.variable(lit)
            if (v == auxBoolVar) return@forEachRepairIndex
            val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
            val change = if (isTrue) -weights[i] else weights[i]
            val newDist = distance(sum + change)
            val improvesSame = if (wantHolds) newDist <= curDist else newDist >= curDist
            if (improvesSame) sink.addBoolFlip(v)
            val improvesOpp = if (wantHolds) newDist >= curDist else newDist <= curDist
            if (improvesOpp && !improvesSame) sink.addCompound(listOf(auxFlip, BoolFlip(v)))
        }
    }
}
