package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

// A state over [problem] without assumptions that records undo entries and stands at decision [level].
internal fun recordingState(problem: Problem, level: Int = 0): PropagationState {
    val state = PropagationState(problem, Assumptions.None)
    state.undoLogging = true
    if (level > 0) state.currentLevel = level
    return state
}

internal fun rootPropagatedState(problem: Problem, resumable: Boolean = false): PropagationState {
    val state = PropagationState(problem, Assumptions.None)
    if (resumable) {
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
    } else {
        assertNull(state.runToFixpoint(allFactors = true))
    }
    state.undoLogging = true
    return state
}

// The clause that forced the pin of Boolean variable [v], or null for a decision or a pin without recorded antecedents.
internal fun PropagationSession.boolReasonClause(v: Int): IntArray? {
    val antecedents = explanationState.boolAntecedentsOf(v) ?: return null
    return boolValue(v)?.let { intArrayOf(Lit.make(v, it), *antecedents) }
}

internal fun PropagationSession.exportGlueClauses(
    maxLbd: Int,
    maxLen: Int,
    skipPermanent: Boolean = false,
): List<SharedClause> = assertNotNull(exportGlueClausesBounded(maxLbd, maxLen, skipPermanent) { false })

// Jumps back to the level [learned] asserts at and admits its row there.
internal fun PropagationSession.admitLearnedRow(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow) {
    popToLevel(learned.backjumpLevel)
    assertIs<PropagationResult.Implied>(addLearnedIntegerRow(learned.row, learned.lbd))
}
