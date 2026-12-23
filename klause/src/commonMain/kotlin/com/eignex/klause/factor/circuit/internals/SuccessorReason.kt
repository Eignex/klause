package com.eignex.klause.factor.circuit.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.exclusionLiteral

// Clause-form literals over the successor variables, each false in the current state.
internal class SuccessorReason(val state: PropagationState, private val succ: IntArray) {
    private val cited = ReasonLiterals()

    fun add(literal: Int): SuccessorReason = apply { cited.add(literal) }

    fun addAll(antecedent: IntArray?): SuccessorReason = apply { cited.addAll(antecedent) }

    fun lower(v: Int): SuccessorReason {
        val d = state.intDomains[v]
        return if (d.min > state.rootDomains[v].min) add(Lit.make(state.atomVarGe(v, d.min), false)) else this
    }

    fun upper(v: Int): SuccessorReason {
        val d = state.intDomains[v]
        return if (d.max < state.rootDomains[v].max) add(Lit.make(state.atomVarLe(v, d.max), false)) else this
    }

    fun lacks(u: Int, target: Int): SuccessorReason = add(
        if (state.undoLogging) {
            state.exclusionLiteral(succ[u], target.toLong(), state.undo.size)
        } else if (target.toLong() in state.rootDomains[succ[u]]) {
            Lit.make(state.atomVarEq(succ[u], target.toLong()), true)
        } else {
            Lit.NONE
        },
    )

    // No arc leaves the set, except possibly to also.
    fun closed(inside: BooleanArray, also: Int = -1): SuccessorReason =
        lacksArcs { from, to -> inside[from] && !inside[to] && to != also }

    // No arc enters the set.
    fun unentered(inside: BooleanArray): SuccessorReason = lacksArcs { from, to -> !inside[from] && inside[to] }

    private inline fun lacksArcs(crossing: (from: Int, to: Int) -> Boolean): SuccessorReason {
        for (u in succ.indices) {
            for (t in succ.indices) if (crossing(u, t) && t.toLong() !in state.intDomains[succ[u]]) lacks(u, t)
        }
        return this
    }

    fun literals(): IntArray = cited.literals()

    fun literalsOrNull(): IntArray? = cited.literalsOrNull()
}
