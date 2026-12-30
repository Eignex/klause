package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.bool.internals.ExactBooleanSum
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.arithmetic.forEachRepairIndex
import com.eignex.klause.localsearch.factor.bool.internals.reifiedDegree
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.ExactIntSum

internal class ExactPseudoBooleanInvariant(
    constants: IntegralConstants,
    literals: IntArray,
    private val op: PbOp,
    private val auxBoolVar: Int = -1,
) : Invariant {
    private val body = ExactBooleanSum(constants, literals)
    private val index = IntIntMap.build(body.vars, IntArray(body.vars.size) { it }, absent = -1)

    private class Sum {
        val value = ExactIntSum()
        val candidate = ExactIntSum()
        val residual = ExactIntSum()
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val sum = Sum().also { state.refPayload[factorId] = it }
        body.sumInto(sum.value, state.assignment::boolValue)
    }

    private fun sumOf(state: LocalSearchState, factorId: Int): Sum = state.refPayload[factorId] as Sum

    private fun aux(state: LocalSearchState): Boolean = auxBoolVar < 0 || state.assignment.boolValue(auxBoolVar)

    private fun bodyDegree(value: ExactIntSum, scratch: ExactIntSum, softCap: Int): Int {
        if (body.holds(value, op)) return 0
        scratch.copyFrom(value)
        if (body.longCoeffs != null) scratch.subtract(body.longBound) else scratch.subtract(body.bound)
        return compressViolation(scratch.saturatedAbsLong(), softCap)
    }

    private fun degree(value: ExactIntSum, scratch: ExactIntSum, aux: Boolean, softCap: Int): Int =
        if (auxBoolVar < 0) {
            bodyDegree(value, scratch, softCap)
        } else {
            reifiedDegree(aux, body.holds(value, op)) { bodyDegree(value, scratch, softCap) }
        }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val sum = sumOf(state, factorId).value
        return if (auxBoolVar < 0) !body.holds(sum, op) else aux(state) != body.holds(sum, op)
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val sum = sumOf(state, factorId)
        return degree(sum.value, sum.residual, aux(state), state.violationSoftCap)
    }

    private fun applyFlipTo(target: ExactIntSum, boolVar: Int, before: Boolean) {
        val k = index[boolVar]
        if (k < 0) return
        if (before) body.subtractTerm(target, k) else body.addTerm(target, k)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val sum = sumOf(state, factorId)
        val a = aux(state)
        val nextAux = if (boolVar == auxBoolVar) !a else a
        sum.candidate.copyFrom(sum.value)
        applyFlipTo(sum.candidate, boolVar, state.assignment.boolValue(boolVar))
        return degree(sum.candidate, sum.residual, nextAux, state.violationSoftCap) -
            degree(sum.value, sum.residual, a, state.violationSoftCap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        applyFlipTo(sumOf(state, factorId).value, boolVar, !state.assignment.boolValue(boolVar))
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        forEachRepairIndex(state, body.vars.size) { i ->
            val variable = body.vars[i]
            if (deltaIfBoolFlipped(state, factorId, variable) <= 0) sink.addChannelingBoolFlip(state, variable)
        }
        if (auxBoolVar >= 0) sink.addChannelingBoolFlip(state, auxBoolVar)
    }
}
