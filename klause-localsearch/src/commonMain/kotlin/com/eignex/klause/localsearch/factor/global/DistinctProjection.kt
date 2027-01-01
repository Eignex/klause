package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.affineIntegerOperands
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.bool.internals.reifiedDegree
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

@InternalKlauseApi
fun AllDifferent.scoringView(): Invariant = affineIntegerOperands()?.let {
    AffineDistinctInvariant(it.vars, it.offsets)
} ?: DistinctInvariant(this)

private class DistinctInvariant(private val factor: AllDifferent) : Invariant {
    private fun score(
        state: LocalSearchState,
        changedInteger: Int = -1,
        integer: Long = 0,
        changedReal: Int = -1,
        real: Double = 0.0,
        flippedBoolean: Int = -1,
    ): Int {
        fun realValue(id: Int): Double = if (id == changedReal) real else state.assignment.realValue(id)
        if (factor.variables.reals.any { !realValue(it).isFinite() }) {
            return compressViolation(Long.MAX_VALUE, state.violationSoftCap)
        }
        fun boolean(id: Int): Boolean = state.assignment.boolValue(id) xor (id == flippedBoolean)
        val collisions = factor.collisions(
            { bigIntOf(if (it == changedInteger) integer else state.assignment.intValue(it)) },
            ::boolean,
            { requireNotNull(BigFraction.ofDouble(realValue(it))) },
        )
        val holds = collisions == 0
        val wanted = factor.activator == LinearRow.ALWAYS || boolean(factor.activator)
        return reifiedDegree(wanted, holds) { compressViolation(collisions.toLong(), state.violationSoftCap) }
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0
    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)
    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, changedInteger = intVar, integer = newValue) - score(state)
    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int =
        score(state, changedReal = realVar, real = newValue) - score(state)
    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state, flippedBoolean = boolVar) - score(state)
    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (factor.activator != LinearRow.ALWAYS && score(state) != 0) sink.addBoolFlip(factor.activator)
    }
}
