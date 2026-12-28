package com.eignex.klause.solver.search

/** A component that can propose one unassigned literal to branch on, its preferred value first. */
abstract class LiteralSplitComponent internal constructor(
    final override val branchKind: SearchBranchKind,
) : SearchBrancher, SearchBranchProposal, NonAssertingComponent {
    internal var context: SearchContext? = null
    private var splitLiteral = -1

    internal val currentLevel: Int get() = context?.decisionLevel ?: 0
    internal val splitPending: Boolean get() = splitLiteral >= 0

    internal fun splitOn(literal: Int) {
        splitLiteral = literal
    }

    internal fun clearSplit() {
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
