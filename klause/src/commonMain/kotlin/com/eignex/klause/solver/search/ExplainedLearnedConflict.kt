package com.eignex.klause.solver.search

internal class ExplainedLearnedConflict(
    private val explanation: SearchExplanation,
    override val decisionLevel: Int,
    override val decisionLevels: IntArray,
    private val additionalUnits: List<SearchExplanation> = emptyList(),
) : SearchLearnedConflict {
    override val lbd: Int get() = decisionLevels.toSet().size
    override val guardLiterals: IntArray get() = explanation.literals

    override fun apply(session: SearchSession): SearchLearnedConflictResult {
        session.learn(explanation)
        for (unit in additionalUnits) session.learn(unit)
        return when (session.propagate()) {
            ComponentResult.Consistent -> SearchLearnedConflictResult.Resume
            is ComponentResult.Conflict -> SearchLearnedConflictResult.Chronological
            ComponentResult.Indeterminate -> SearchLearnedConflictResult.Indeterminate
        }
    }
}
