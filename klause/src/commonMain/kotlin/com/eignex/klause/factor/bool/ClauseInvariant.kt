package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.findTrueLitExcept
import com.eignex.klause.factor.bool.internals.litTrueInLsState
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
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

    private fun packWatches(first: Int, second: Int): Long =
        (second.toLong() shl 32) or (first.toLong() and 0xFFFFFFFFL)

    companion object {
        private val small = ClauseInvariant()

        // Small clauses need only the immutable model data and the state's packed watch slots.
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
        val literals = clause.literals
        if (clause.tautological) {
            state.intPayload[factorId] = 1
            return
        }
        if (literals.isEmpty()) {
            state.longPayload[factorId] = packWatches(-1, -1)
            state.intPayload[factorId] = 0
            return
        }
        val w1: Int
        val w2: Int
        var first = -1
        var second = -1
        var trueCount = 0
        for (i in literals.indices) {
            if (litTrueInLsState(state, literals, i)) {
                trueCount++
                if (first == -1) {
                    first = i
                } else if (second == -1) {
                    second = i
                }
            }
        }
        if (first == -1) {
            w1 = 0
            w2 = if (literals.size > 1) 1 else -1
        } else if (second == -1) {
            w1 = first
            w2 = if (literals.size > 1) (if (first == 0) 1 else 0) else -1
        } else {
            w1 = first
            w2 = second
        }
        state.longPayload[factorId] = packWatches(w1, w2)
        state.intPayload[factorId] = trueCount
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val clause = clause(state, factorId)
        val literals = clause.literals
        if (clause.tautological) return false
        if (literals.isEmpty()) return true
        val watches = state.longPayload[factorId]
        val w1 = watches.toInt()
        val w2 = (watches ushr 32).toInt()
        if (litTrueInLsState(state, literals, w1)) return false
        if (w2 >= 0 && litTrueInLsState(state, literals, w2)) return false
        return true
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val trueCount = state.intPayload[factorId]
        if (trueCount > 1) return 0
        val clause = clause(state, factorId)
        if (clause.tautological) return 0
        val li = litIndexForVar(clause.literals, boolVar)
        return when {
            li < 0 -> 0
            trueCount == 0 -> -1
            litTrueInLsState(state, clause.literals, li) -> 1
            else -> 0
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val clause = clause(state, factorId)
        val literals = clause.literals
        if (clause.tautological) return
        val li = litIndexForVar(literals, boolVar)
        if (li >= 0) state.intPayload[factorId] += if (litTrueInLsState(state, literals, li)) 1 else -1
        val watches = state.longPayload[factorId]
        val w1 = watches.toInt()
        val w2 = (watches ushr 32).toInt()
        if (litTrueInLsState(state, literals, w1)) return
        val replacement = findTrueLitExcept(state, literals, w1, w2)
        if (replacement >= 0) state.longPayload[factorId] = packWatches(replacement, w2)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val clause = clause(state, factorId)
        if (clause.tautological) return
        if (!isViolated(state, factorId)) return
        for (v in clause.boolVars) sink.addChannelingBoolFlip(state, v)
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
                val oldCriticalIdx = findTrueLitExcept(state, literals, li)
                if (oldCriticalIdx >= 0) {
                    state.boolBreakCount[Lit.variable(literals[oldCriticalIdx])]--
                }
            }

            oldCount == 2 && newCount == 1 -> {
                val newCriticalIdx = findTrueLitExcept(state, literals, li)
                if (newCriticalIdx >= 0) {
                    state.boolBreakCount[Lit.variable(literals[newCriticalIdx])]++
                }
            }
        }
    }
}
