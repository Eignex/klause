package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.factor.arithmetic.LinearPropagator
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

// The conflict row of `sum(coefficients * variables) <= bound`, premised on [guard] when one is given.
internal fun atMostRow(variables: IntArray, coefficients: LongArray, bound: Long, guard: Int = Lit.NONE) =
    assertNotNull(IntegerConflictRow.source(
        LinearPropagator(intArrayOf(), variables, coefficients, variables, LinearOp.LE, bound),
        useLo = true, guard = guard))

// `2x + y <= z` and `2x <= y` over x in 0..6, y in 0..12 and z in 0..24. Holding z at 7 or below makes x >= 2 a
// conflict that only the combination of both rows explains. [columns] and [factors] follow the ones above.
internal fun doublingProblem(
    numBoolVars: Int = 0,
    z: IntDomain = IntDomain(0, 24),
    columns: Array<IntDomain> = emptyArray(),
    factors: List<Factor> = emptyList(),
) = Problem(numBoolVars, 3 + columns.size, arrayOf(IntDomain(0, 6), IntDomain(0, 12), z, *columns),
    listOf<Factor>(
        Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
    ) + factors)

// `2x <= y_i` for each of [width] columns y_i, whose sum stays within column `width + 1`.
// [columns] and [factors] follow the base columns and rows.
internal fun summedDoublingSession(
    width: Int,
    columns: Array<IntDomain> = emptyArray(),
    factors: List<Factor> = emptyList(),
): PropagationSession {
    val baseFactors = List<Factor>(width + 1) { index ->
        if (index == width) Linear(IntArray(width + 1) { if (it == width) -1 else 1 },
            IntArray(width + 1) { it + 1 }, LinearOp.LE, 0)
        else Linear(intArrayOf(2, -1), intArrayOf(0, index + 1), LinearOp.LE, 0)
    }
    val baseDomains = Array(width + 2) {
        IntDomain(0, when (it) {
            0 -> 6
            width + 1 -> 288
            else -> 12
        })
    }
    return PropagationSession(
        Problem(0, width + 2 + columns.size, arrayOf(*baseDomains, *columns), baseFactors + factors),
        pbLearning = false,
    ).apply { enableIntegerRowLearning() }
}

// Branches [doublingProblem] into its conflict while [active] holds, and at column midpoints otherwise.
internal fun doublingConflictBranching(active: () -> Boolean) = CpBranching { session, sourceIntId ->
    val target = session.intDomain(2)
    val x = session.intDomain(0)
    when {
        active() && target.min <= 7 && target.max > 7 ->
            listOf(SearchDecision.IntAtMost(2, 7), SearchDecision.IntAtLeast(2, 8))
        active() && x.min < 2 && x.max >= 2 ->
            listOf(SearchDecision.IntAtLeast(0, 2), SearchDecision.IntAtMost(0, 1))
        else -> CpBranching.Middle.alternatives(session, sourceIntId)
    }
}

// A session over [clauses] alone, on the native clause engine when [nativeSat] is set and the general one otherwise.
internal fun clauseSession(numBoolVars: Int, vararg clauses: Clause, nativeSat: Boolean): PropagationSession {
    val session = PropagationSession(Problem(numBoolVars, 0, emptyArray(), clauses.toList()), nativeSat = nativeSat)
    assertEquals(nativeSat, session.usesNativeSat)
    return session
}

// An unfunded sweep defers at the first piece it finds to release, so it completes only when none is left.
internal fun cleanupFinished(session: PropagationSession): Boolean =
    session.explanationState.sweepRetiredLearnedMemory(ReclamationPreparation(0L, 0L, { false }, {}))

internal fun sweepFinished(sweep: (ReclamationPreparation) -> Unit): Boolean = try {
    sweep(ReclamationPreparation(0L, 0L, { false }, {}))
    true
} catch (_: ReclamationPreparation.Deferred) {
    false
}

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

internal fun twoIntVars(): Problem = intColumns(IntDomain(0, 5), IntDomain(0, 5))

internal fun materializeAllAtoms(s: PropagationState, numVars: Int, hi: Int) {
    for (v in 0 until numVars) {
        for (k in 0..hi) {
            s.atomVarGe(v, k.toLong())
            s.atomVarLe(v, k.toLong())
            s.atomVarEq(v, k.toLong())
        }
    }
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
