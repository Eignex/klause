package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class ExplainedLearnedConflict(
    private val explanation: SearchExplanation,
    override val decisionLevel: Int,
    override val decisionLevels: IntArray,
) : SearchLearnedConflict {
    override val asserting: Boolean get() = true
    override val lbd: Int get() = decisionLevels.size
    override val guardLiterals: IntArray get() = explanation.literals

    override fun apply(session: SearchSession): SearchLearnedConflictResult {
        session.learn(explanation)
        // When target backjump was clamped to queryRoot, the asserting literal may remain falsified
        // under active query assumptions; refute the query root instead of resuming a stuck state.
        if (explanation.literals.all(session::isFalseLiteral)) {
            session.recordQueryRootConflict(explanation)
            if (session.decisionLevel == 0) session.recordRootConflict(ComponentResult.Conflict(explanation))
            return SearchLearnedConflictResult.Chronological
        }
        return when (val propagated = session.propagate()) {
            ComponentResult.Consistent -> SearchLearnedConflictResult.Resume
            is ComponentResult.Conflict -> {
                session.recordQueryRootConflict(propagated.explanation)
                SearchLearnedConflictResult.Chronological
            }
            ComponentResult.Indeterminate -> SearchLearnedConflictResult.Indeterminate
        }
    }
}
