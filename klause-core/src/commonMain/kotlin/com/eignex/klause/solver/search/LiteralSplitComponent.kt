package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

/** A component that can propose one unassigned literal to branch on, its preferred value first. */
abstract class LiteralSplitComponent @InternalKlauseApi constructor(
    final override val branchKind: SearchBranchKind,
) : SearchBrancher, SearchBranchProposal, NonAssertingComponent {
    @InternalKlauseApi
    var context: SearchContext? = null
    private var splitLiteral = -1

    @InternalKlauseApi
    val currentLevel: Int get() = context?.decisionLevel ?: 0

    @InternalKlauseApi
    val splitPending: Boolean get() = splitLiteral >= 0

    @InternalKlauseApi
    fun splitOn(literal: Int) {
        splitLiteral = literal
    }

    @InternalKlauseApi
    fun clearSplit() {
        splitLiteral = -1
    }

    final override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
        ComponentResult.Consistent

    override fun retract(decisionLevel: Int) = clearSplit()

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val literal = splitLiteral
        clearSplit()
        if (literal < 0 || context.boolValue(literal ushr 1) != null) return null
        return listOf(SearchDecision.Bool(literal), SearchDecision.Bool(literal xor 1))
    }
}
