package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.buildSignedWeightByVar
import com.eignex.klause.factor.bool.internals.reifiedBoolApply
import com.eignex.klause.factor.bool.internals.reifiedBoolDelta
import com.eignex.klause.factor.bool.internals.reifiedBoolUpdateBreakMake
import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.bool.internals.signedFlipDelta
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move.BoolFlip
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntLongMap

internal class ReifiedCardinalityInvariant(
    private val auxBoolVar: Int,
    private val distinct: IntArray,
    private val weights: LongConstList,
    private val min: Int,
    private val max: Int,
    private val boolVars: IntArray,
) : Invariant {

    private val signedByVar: IntLongMap = buildSignedWeightByVar(weights, distinct)

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        state.assignment.boolValue(auxBoolVar) != reifHolds(state.longPayload[factorId])

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val n = state.longPayload[factorId]
        return when {
            aux == reifHolds(n) -> 0
            aux -> compressViolation(reifDistance(n), state.violationSoftCap)
            else -> 1
        }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var count = 0L
        for (i in distinct.indices) {
            if (Lit.evaluate(distinct[i], state.assignment.boolValue(Lit.variable(distinct[i])))) {
                count += weights.at(i)
            }
        }
        state.longPayload[factorId] = count
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        reifiedBoolDelta(state, factorId, boolVar, auxBoolVar, signedByVar) { total, aux, cap ->
            reifDegree(total, aux, cap)
        }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        reifiedBoolApply(state, factorId, boolVar, auxBoolVar, signedByVar) { total, aux, cap ->
            reifDegree(total, aux, cap)
        }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val aux = state.assignment.boolValue(auxBoolVar)
        val n = state.longPayload[factorId]
        if (aux == reifHolds(n)) return
        sink.addBoolFlip(auxBoolVar)
        val auxFlip = BoolFlip(auxBoolVar)
        val wantInRange = aux
        val auxDelta = signedFlipDelta(state, signedByVar, auxBoolVar, current = true)
        for (v in boolVars) {
            if (v == auxBoolVar) continue
            val delta = signedFlipDelta(state, signedByVar, v, current = true)
            val newN = n + delta
            if (wantInRange == reifHolds(newN)) sink.addBoolFlip(v)
            if (wantInRange != reifHolds(newN + auxDelta)) sink.addCompound(listOf(auxFlip, BoolFlip(v)))
        }
    }

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        reifiedBoolUpdateBreakMake(state, factorId, flippedVar, auxBoolVar, signedByVar, boolVars) { total, aux, cap ->
            reifDegree(total, aux, cap)
        }
    }

    private fun reifHolds(n: Long): Boolean = n >= min && n <= max

    private fun reifDistance(n: Long): Long = (if (n < min) min - n else 0L) + (if (n > max) n - max else 0L)

    private fun reifDegree(n: Long, aux: Boolean, softCap: Int): Int =
        reifiedDegree(aux, reifHolds(n)) { compressViolation(reifDistance(n), softCap) }
}
