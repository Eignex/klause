package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.findTrueLitExceptIndex
import com.eignex.klause.factor.bool.internals.litTrueInLsState
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.DegreeUpdatingInvariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntIntMap

internal class ClauseInvariant private constructor(private val clause: Clause? = null) : DegreeUpdatingInvariant {
    private val litIndexByVar: IntIntMap? = clause?.literals?.let { literals ->
        IntIntMap.build(
            keys = IntArray(literals.size) { Lit.variable(literals[it]) },
            values = IntArray(literals.size) { it },
            absent = -1,
        )
    }

    private fun clause(state: LocalSearchState, factorId: Int): Clause =
        clause ?: state.problem.factors[factorId] as Clause

    private fun litIndexForVar(literals: IntArray, v: Int): Int {
        litIndexByVar?.let { return it[v] }
        for (i in literals.indices) if (Lit.variable(literals[i]) == v) return i
        return -1
    }

    companion object {
        private const val LINEAR_SCAN_LIMIT = 4
        val short = ClauseInvariant()

        fun of(clause: Clause): ClauseInvariant =
            if (clause.literals.size <= LINEAR_SCAN_LIMIT || clause.tautological) short else ClauseInvariant(clause)
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        clause?.let { state.setClauseCount(factorId, trueCount(state, it.literals)) }
    }

    private fun trueCount(state: LocalSearchState, literals: IntArray): Int {
        var count = 0
        for (i in literals.indices) if (litTrueInLsState(state, literals, i)) count++
        return count
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        if (clause != null) return state.clauseCount(factorId) == 0
        val shortClause = clause(state, factorId)
        if (shortClause.tautological) return false
        val literals = shortClause.literals
        for (i in literals.indices) if (litTrueInLsState(state, literals, i)) return false
        return true
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val clause = clause(state, factorId)
        if (clause.tautological) return 0
        val literals = clause.literals
        val index = litIndexForVar(literals, boolVar)
        if (index < 0) return 0
        val count = if (this.clause != null) state.clauseCount(factorId) else trueCount(state, literals)
        return when {
            count == 0 -> -1
            count == 1 && litTrueInLsState(state, literals, index) -> 1
            else -> 0
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val row = clause(state, factorId)
        if (row.tautological) return 0
        val literals = row.literals
        val index = litIndexForVar(literals, boolVar)
        if (index < 0) return 0
        val change = if (litTrueInLsState(state, literals, index)) 1 else -1
        val after = if (clause == null) trueCount(state, literals) else state.clauseCount(factorId) + change
        if (clause != null) state.setClauseCount(factorId, after)
        return (if (after == 0) 1 else 0) - (if (after == change) 1 else 0)
    }

    override fun applyIntSetDegree(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        violationDegree(state, factorId)

    override fun applyBoolFlipDegree(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val longClause = clause ?: return if (isViolated(state, factorId)) 1 else 0
        val literals = longClause.literals
        val index = litIndexForVar(literals, boolVar)
        val before = state.clauseCount(factorId)
        if (index < 0) return if (before == 0) 1 else 0
        val after = before + if (litTrueInLsState(state, literals, index)) 1 else -1
        state.setClauseCount(factorId, after)
        return if (after == 0) 1 else 0
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        for (v in clause(state, factorId).boolVars) sink.addChannelingBoolFlip(state, v)
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    // Only transitions crossing 0 or 1 true literals change break or make contributions.
    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val clause = clause(state, factorId)
        if (clause.tautological) return
        val literals = clause.literals
        val index = litIndexForVar(literals, flippedVar)
        if (index < 0) return
        val after = if (this.clause != null) state.clauseCount(factorId) else trueCount(state, literals)
        val nowTrue = litTrueInLsState(state, literals, index)
        val before = if (nowTrue) after - 1 else after + 1
        when {
            before == 0 -> {
                for (v in clause.boolVars) state.boolMakeCount[v]--
                state.boolBreakCount[flippedVar]++
            }
            after == 0 -> {
                state.boolBreakCount[flippedVar]--
                for (v in clause.boolVars) state.boolMakeCount[v]++
            }
            before == 1 || after == 1 -> {
                val critical = findTrueLitExceptIndex(state, literals, index)
                if (critical >= 0) {
                    state.boolBreakCount[Lit.variable(literals[critical])] += if (after == 1) 1 else -1
                }
            }
        }
    }
}
