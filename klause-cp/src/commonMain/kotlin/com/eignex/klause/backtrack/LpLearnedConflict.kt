package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.LearnedConstraint
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchPendingLearnedPropagation
import com.eignex.klause.solver.search.SearchSession

@InternalKlauseApi
class LpLearnedConflict(
    private val learned: LearnedConstraint,
    private val cp: CpSearchComponent,
) : SearchLearnedConflict, SearchPendingLearnedPropagation {
    override var propagationPending = false
        private set
    override val decisionLevel: Int get() = cp.sharedLevelForNative(learned.backjumpLevel)
    override val asserting: Boolean get() = learned.asserting
    override val lbd: Int get() = learned.lbd
    override val guardLiterals: IntArray get() = learned.guardLiterals
    override val decisionLevels: IntArray get() = learned.decisionLevels

    override fun apply(session: SearchSession): SearchLearnedConflictResult {
        propagationPending = false
        // An empty clause rests on no decision, so the run it was retracted to holds no point. A bound proved through
        // the optimality gap was recorded before the prune issued this consequence.
        if (learned.isContradiction) return SearchLearnedConflictResult.Exhausted
        val result = cp.session.addLearned(learned)
        return cp.afterLearned(result, session, ::continuePropagation) { LpLearnedConflict(it, cp) }
    }

    override fun continuePropagation(session: SearchSession): ComponentResult {
        propagationPending = false
        if (cp.session.fixpointCancelled) return ComponentResult.Indeterminate
        val result = session.propagate()
        propagationPending = result == ComponentResult.Indeterminate && !cp.session.fixpointCancelled
        return result
    }
}
