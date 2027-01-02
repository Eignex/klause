package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef

// The unassigned variable with the most fractional LP value. Advisory only: on null the descent uses the configured
// selector, and any chosen variable is a sound branch. It lives in the search layer because it reads VarRef and the
// search-owned LpHints; the engine only records LP solutions.
@InternalKlauseApi
fun LpEngine.lpBranchPick(
    session: PropagationSession,
    hints: LpHints?,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
): VarRef? {
    if (hints == null || !hints.hasBranchPoint) return null
    if (problem.numBoolVars + problem.numIntVars > tuning.lpGuidanceMaxCandidates) return null
    noteNodeOverhead((problem.numBoolVars.toLong() + problem.numIntVars) * LpNodeOverhead.GUIDANCE)
    var best: VarRef? = null
    var bestScore = if (isLpTree) Double.NEGATIVE_INFINITY else LP_BRANCH_MIN_SCORE
    for (b in 0 until problem.numBoolVars) {
        if (session.boolValue(b) != null) continue
        val s = if (isLpTree) hints.lpTreeScore(b, isBool = true) else hints.branchScore(b, isBool = true)
        if (!s.isNaN() && s > bestScore) {
            bestScore = s
            best = VarRef.Bool(b)
        }
    }
    for (i in 0 until problem.numIntVars) {
        if (session.intDomain(i).isFixed) continue
        val s = if (isLpTree) hints.lpTreeScore(i, isBool = false) else hints.branchScore(i, isBool = false)
        if (!s.isNaN() && s > bestScore) {
            bestScore = s
            best = VarRef.IntVar(i)
        }
    }
    return best
}
