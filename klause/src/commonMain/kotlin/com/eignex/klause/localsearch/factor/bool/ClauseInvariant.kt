package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.bool.CLAUSE_LINEAR_SCAN_LIMIT
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.arithmetic.forEachRepairIndex
import com.eignex.util.collections.IntIntMap

internal class ClauseInvariant private constructor(private val clause: Clause? = null) : Invariant {

    private val litIndexByVar: IntIntMap? = clause?.takeIf {
        !it.tautological && it.literals.size > CLAUSE_LINEAR_SCAN_LIMIT
    }?.literals?.let { literals ->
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
        private val small = ClauseInvariant()

        // Small clauses share the linear lookup and read their literals from the model.
        fun of(clause: Clause): ClauseInvariant =
            if (clause.literals.size <= CLAUSE_LINEAR_SCAN_LIMIT || clause.tautological) {
                small
            } else {
                ClauseInvariant(clause)
            }

        // Retains the clause directly so wrappers such as Reified never read state.problem.factors[factorId].
        fun owned(clause: Clause): ClauseInvariant = ClauseInvariant(clause)
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val clause = clause(state, factorId)
        if (clause.tautological) {
            state.intPayload[factorId] = 1
            state.longPayload[factorId] = -1L
            return
        }
        var trueCount = 0
        var trueVariables = 0L
        for (lit in clause.literals) {
            val variable = Lit.variable(lit)
            if (Lit.evaluate(lit, state.assignment.boolValue(variable))) {
                trueCount++
                trueVariables = trueVariables xor variable.toLong()
            }
        }
        state.intPayload[factorId] = trueCount
        state.longPayload[factorId] = trueVariables
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] == 0

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        when (state.intPayload[factorId]) {
            0 -> if (litIndexForVar(clause(state, factorId).literals, boolVar) >= 0) -1 else 0
            1 -> if (state.longPayload[factorId] == boolVar.toLong()) 1 else 0
            else -> 0
        }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val clause = clause(state, factorId)
        if (clause.tautological) return
        val li = litIndexForVar(clause.literals, boolVar)
        if (li < 0) return
        state.intPayload[factorId] += if (litTrueInLsState(state, clause.literals, li)) 1 else -1
        // Each variable occurs once. Toggling its id in the XOR reveals the sole survivor at count one.
        state.longPayload[factorId] = state.longPayload[factorId] xor boolVar.toLong()
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val clause = clause(state, factorId)
        if (clause.tautological) return
        if (!isViolated(state, factorId)) return
        forEachRepairIndex(state, clause.literals.size) { i ->
            sink.addChannelingBoolFlip(state, Lit.variable(clause.literals[i]))
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    // Only transitions of `numTrueLits` between 0, 1 and 2 change contributions:
    //  - `0→1`: `flippedVar` is the sole true literal and gains a break.
    //  - `1→0`: every variable becomes a make candidate.
    //  - `1→2`: the former sole true literal loses its break.
    //  - `2→1`: the remaining true literal gains a break.
    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val clause = clause(state, factorId)
        val literals = clause.literals
        if (clause.tautological) return
        val li = litIndexForVar(literals, flippedVar)
        if (li < 0) return
        val newCount = state.intPayload[factorId]
        val nowTrue = litTrueInLsState(state, literals, li)
        val oldCount = if (nowTrue) newCount - 1 else newCount + 1
        when {
            oldCount == 0 && newCount == 1 -> {
                for (v in clause.boolVars) state.boolMakeCount[v]--
                state.boolBreakCount[flippedVar]++
            }

            oldCount == 1 && newCount == 0 -> {
                state.boolBreakCount[flippedVar]--
                for (v in clause.boolVars) state.boolMakeCount[v]++
            }

            oldCount == 1 && newCount == 2 -> {
                val oldCritical = state.longPayload[factorId].toInt() xor flippedVar
                state.boolBreakCount[oldCritical]--
            }

            oldCount == 2 && newCount == 1 -> {
                state.boolBreakCount[state.longPayload[factorId].toInt()]++
            }
        }
    }
}

private fun litTrueInLsState(state: LocalSearchState, literals: IntArray, idx: Int): Boolean {
    if (idx < 0) return false
    val lit = literals[idx]
    return Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))
}
