package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.LpBranchTraceObserver
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.math.ulp

// The unassigned variable with the highest reduced-cost × fractionality score. Advisory only: on null the
// descent uses the configured selector, and any chosen variable is a sound branch. It lives in the search
// layer because it reads VarRef and the search-owned LpHints; the engine only records LP solutions.
internal fun LpEngine.lpBranchPick(
    session: PropagationSession,
    hints: LpHints?,
    trace: LpBranchTraceObserver? = null,
): VarRef? {
    hints ?: return null
    if (problem.numBoolVars + problem.numIntVars > LP_BRANCH_SCAN_CAP) return null
    if (hints.hasComponentValues) {
        hints.selected(null)
        return null
    }
    noteNodeOverhead((problem.numBoolVars.toLong() + problem.numIntVars) * LpNodeOverhead.GUIDANCE)
    var best: VarRef? = null
    var bestScore = LP_BRANCH_MIN_SCORE
    for (b in 0 until problem.numBoolVars) {
        if (session.boolValue(b) != null) continue
        val s = hints.branchScore(b, isBool = true)
        if (outranks(s, bestScore, best)) {
            bestScore = s
            best = VarRef.Bool(b)
        }
    }
    for (i in 0 until problem.numIntVars) {
        val observer = trace?.takeIf { it.tracesScore(i) }
        if (session.intDomain(i).isFixed) {
            if (observer != null) hints.traceIntScore(i, false, Double.NaN, observer)
            continue
        }
        val s = hints.branchScore(i, isBool = false)
        if (observer != null) hints.traceIntScore(i, true, s, observer)
        if (outranks(s, bestScore, best)) {
            bestScore = s
            best = VarRef.IntVar(i)
        }
    }
    val nominated = if (!hints.hasDirectionalCandidates) best.also { hints.selected(null) }
    else hints.pickVariable(best, LP_BRANCH_MIN_SCORE,
        available = { variable ->
            when (variable) {
                is VarRef.Bool -> session.boolValue(variable.varId) == null
                is VarRef.IntVar -> !session.intDomain(variable.varId).isFixed
            }
        },
        cancelled = { params.cancellation() })
    trace?.onNomination(best, nominated)
    return nominated
}

// Keep the scan winner when rounding can account for the gap between two advisory scores.
private fun outranks(score: Double, bestScore: Double, best: VarRef?): Boolean =
    score > bestScore && (best == null || score == Double.POSITIVE_INFINITY ||
        score - bestScore > 8.0 * maxOf(score.ulp, bestScore.ulp))

// Below this a variable is effectively LP-integral or cost-free, so the configured selector decides.
private const val LP_BRANCH_MIN_SCORE = 1e-9

// The per-decision scan is O(vars).
private const val LP_BRANCH_SCAN_CAP = 8192
