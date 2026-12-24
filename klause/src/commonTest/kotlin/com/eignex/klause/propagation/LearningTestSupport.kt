package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

// The conflict row of `sum(coefficients * variables) <= bound`, premised on [guard] when one is given.
internal fun atMostRow(variables: IntArray, coefficients: LongArray, bound: Long, guard: Int = Lit.NONE) =
    assertNotNull(IntegerConflictRow.source(
        LinearPropagator(intArrayOf(), variables, coefficients, variables, LinearOp.LE, bound),
        useLo = true, guard = guard))

// `2x + y <= z` and `2x <= y` over x in 0..6, y in 0..12 and z in 0..24. Holding z at 7 or below makes x >= 2 a
// conflict that only the combination of both rows explains.
internal fun doublingProblem(numBoolVars: Int = 0) = Problem(numBoolVars, 3,
    arrayOf(IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24)), arrayOf(
        Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
    ))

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

// A state over [problem] without assumptions that records undo entries and stands at decision [level].
internal fun recordingState(problem: Problem, level: Int = 0): PropagationState {
    val state = PropagationState(problem, Assumptions.None)
    state.undoLogging = true
    if (level > 0) state.currentLevel = level
    return state
}

internal fun twoIntVars(): Problem = Problem(
    numBoolVars = 0,
    numIntVars = 2,
    intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
    factors = emptyList(),
)

internal fun materializeAllAtoms(s: PropagationState, numVars: Int, hi: Int) {
    for (v in 0 until numVars) {
        for (k in 0..hi) {
            s.atomVarGe(v, k.toLong())
            s.atomVarLe(v, k.toLong())
            s.atomVarEq(v, k.toLong())
        }
    }
}
