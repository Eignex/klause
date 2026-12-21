package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.ExactBooleanSum
import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLong

internal class ExactPseudoBooleanInvariant(
    constants: IntegralConstants,
    literals: IntArray,
    private val op: PbOp,
    private val auxBoolVar: Int = -1,
) : Invariant {
    private val body = ExactBooleanSum(constants, literals)
    private val index = IntIntMap.build(body.vars, IntArray(body.vars.size) { it }, absent = -1)
    private val longCoeffs: LongArray? =
        if (body.bound.fitsLong() && body.coeffs.all { it.fitsLong() }) {
            LongArray(body.coeffs.size) { body.coeffs[it].toLong() }
        } else {
            null
        }
    private val longBound: Long = if (longCoeffs != null) body.bound.toLong() else 0L

    private class Sum {
        val value = ExactIntSum()
        val candidate = ExactIntSum()
        val residual = ExactIntSum()
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val sum = Sum().also { state.refPayload[factorId] = it }
        val acc = sum.value
        val lc = longCoeffs
        if (lc != null) {
            for (k in body.vars.indices) if (state.assignment.boolValue(body.vars[k])) acc.add(lc[k])
        } else {
            for (k in body.vars.indices) if (state.assignment.boolValue(body.vars[k])) acc.add(body.coeffs[k])
        }
    }

    private fun sumOf(state: LocalSearchState, factorId: Int): Sum = state.refPayload[factorId] as Sum

    private fun holds(value: ExactIntSum): Boolean {
        val sign = if (longCoeffs != null) value.compareTo(longBound) else value.compareTo(body.bound)
        return when (op) {
            PbOp.LE -> sign <= 0
            PbOp.GE -> sign >= 0
            PbOp.EQ -> sign == 0
        }
    }

    private fun bodyDegree(value: ExactIntSum, scratch: ExactIntSum, softCap: Int): Int {
        if (holds(value)) return 0
        scratch.copyFrom(value)
        if (longCoeffs != null) scratch.subtract(longBound) else scratch.subtract(body.bound)
        return compressViolation(scratch.saturatedAbsLong(), softCap)
    }

    private fun aux(state: LocalSearchState): Boolean = auxBoolVar < 0 || state.assignment.boolValue(auxBoolVar)

    private fun degree(value: ExactIntSum, scratch: ExactIntSum, aux: Boolean, softCap: Int): Int =
        if (auxBoolVar < 0) {
            bodyDegree(value, scratch, softCap)
        } else {
            reifiedDegree(aux, holds(value)) { bodyDegree(value, scratch, softCap) }
        }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val sum = sumOf(state, factorId).value
        return if (auxBoolVar < 0) !holds(sum) else aux(state) != holds(sum)
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val sum = sumOf(state, factorId)
        return degree(sum.value, sum.residual, aux(state), state.violationSoftCap)
    }

    private fun applyFlipTo(target: ExactIntSum, boolVar: Int, before: Boolean) {
        val k = index[boolVar]
        if (k < 0) return
        val lc = longCoeffs
        if (lc != null) {
            if (before) target.subtract(lc[k]) else target.add(lc[k])
        } else {
            if (before) target.subtract(body.coeffs[k]) else target.add(body.coeffs[k])
        }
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

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val sum = sumOf(state, factorId)
        val a = aux(state)
        val oldAux = if (boolVar == auxBoolVar) !a else a
        val before = degree(sum.value, sum.residual, oldAux, state.violationSoftCap)
        applyFlipTo(sum.value, boolVar, !state.assignment.boolValue(boolVar))
        return degree(sum.value, sum.residual, a, state.violationSoftCap) - before
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        for (variable in body.vars) {
            if (deltaIfBoolFlipped(state, factorId, variable) <= 0) sink.addChannelingBoolFlip(state, variable)
        }
        if (auxBoolVar >= 0) sink.addChannelingBoolFlip(state, auxBoolVar)
    }
}
