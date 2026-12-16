package com.eignex.klause.factor.bool

import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink

internal object ClauseInvariant : Invariant {

    private fun clause(state: LocalSearchState, factorId: Int): Clause = state.problem.factors[factorId] as Clause

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val clause = clause(state, factorId)
        state.intPayload[factorId] = if (clause.tautological) 1 else countTrue(clause, state)
    }

    private fun countTrue(clause: Clause, state: LocalSearchState): Int {
        var count = 0
        val literals = clause.literals
        for (literal in literals) {
            if (Lit.evaluate(literal, state.assignment.boolValue(Lit.variable(literal)))) count++
        }
        return count
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] == 0

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val clause = clause(state, factorId)
        val count = state.intPayload[factorId]
        if (count > 1 || clause.tautological) return 0
        val literal = clause.literalOn(boolVar)
        if (literal == Lit.NONE) return 0
        return if (count == 0) -1 else if (Lit.evaluate(literal, state.assignment.boolValue(boolVar))) 1 else 0
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val clause = clause(state, factorId)
        if (clause.tautological) return 0
        val literal = clause.literalOn(boolVar)
        if (literal == Lit.NONE) return 0
        val before = state.intPayload[factorId]
        val after = before + if (Lit.evaluate(literal, state.assignment.boolValue(boolVar))) 1 else -1
        state.intPayload[factorId] = after
        return when {
            after == 0 -> 1
            before == 0 -> -1
            else -> 0
        }
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        for (v in clause(state, factorId).boolVars) sink.addChannelingBoolFlip(state, v)
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val clause = clause(state, factorId)
        val after = state.intPayload[factorId]
        if (after > 2 || clause.tautological) return
        val literal = clause.literalOn(flippedVar)
        if (literal == Lit.NONE) return
        val nowTrue = Lit.evaluate(literal, state.assignment.boolValue(flippedVar))
        when (after) {
            0 -> {
                state.boolBreakCount[flippedVar]--
                for (v in clause.boolVars) state.boolMakeCount[v]++
            }
            1 -> if (nowTrue) {
                for (v in clause.boolVars) state.boolMakeCount[v]--
                state.boolBreakCount[flippedVar]++
            } else {
                changeOtherBreakCount(state, clause, flippedVar, 1)
            }
            2 -> if (nowTrue) changeOtherBreakCount(state, clause, flippedVar, -1)
        }
    }

    // Only 1 to 2 and 2 to 1 true literals change a different variable's break count.
    private fun changeOtherBreakCount(state: LocalSearchState, clause: Clause, flippedVar: Int, delta: Int) {
        val literals = clause.literals
        for (literal in literals) {
            val variable = Lit.variable(literal)
            if (variable != flippedVar && Lit.evaluate(literal, state.assignment.boolValue(variable))) {
                state.boolBreakCount[variable] += delta
                return
            }
        }
    }
}
