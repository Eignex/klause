package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

@InternalKlauseApi
fun PropagationSession.isOpen(variable: VarRef): Boolean = when (variable) {
    is VarRef.Bool -> needsBoolDecision(variable.varId)
    is VarRef.IntVar -> needsIntDecision(variable.varId)
}

// Visits the variables that still need a decision, bools before ints. Null arrays stand for every variable in id
// order; given arrays restrict the scan to their variables, in their order.
internal inline fun PropagationSession.forEachOpenVariable(
    boolVars: IntArray? = null,
    intVars: IntArray? = null,
    onBool: (Int) -> Unit,
    onInt: (Int) -> Unit,
) {
    for (i in 0 until (boolVars?.size ?: numBoolVars)) {
        val v = if (boolVars == null) i else boolVars[i]
        if (needsBoolDecision(v)) onBool(v)
    }
    for (i in 0 until (intVars?.size ?: problem.numIntVars)) {
        val v = if (intVars == null) i else intVars[i]
        if (needsIntDecision(v)) onInt(v)
    }
}

internal fun PropagationSession.firstOpenVariable(boolVars: IntArray? = null, intVars: IntArray? = null): VarRef? {
    forEachOpenVariable(
        boolVars,
        intVars,
        onBool = { return VarRef.Bool(it) },
        onInt = { return VarRef.IntVar(it) },
    )
    return null
}

internal fun PropagationSession.randomOpenVariable(
    rng: Random,
    boolVars: IntArray? = null,
    intVars: IntArray? = null,
): VarRef? {
    val candidates = ArrayList<VarRef>()
    forEachOpenVariable(
        boolVars,
        intVars,
        onBool = { candidates.add(VarRef.Bool(it)) },
        onInt = { candidates.add(VarRef.IntVar(it)) },
    )
    return if (candidates.isEmpty()) null else candidates[rng.nextInt(candidates.size)]
}

// The open variable with the highest score at least `minScore`, or null when none qualifies. Ties keep the
// earliest visited. A caller that wants the lowest score inverts its bits, which negation would overflow at the
// minimum.
internal inline fun PropagationSession.highestOpenVariable(
    boolVars: IntArray? = null,
    intVars: IntArray? = null,
    minScore: Long = Long.MIN_VALUE,
    boolScore: (Int) -> Long,
    intScore: (Int) -> Long,
): VarRef? {
    var best: VarRef? = null
    var bestScore = minScore
    forEachOpenVariable(
        boolVars,
        intVars,
        onBool = { v ->
            val score = boolScore(v)
            if (score > bestScore || (best == null && score == minScore)) {
                best = VarRef.Bool(v)
                bestScore = score
            }
        },
        onInt = { v ->
            val score = intScore(v)
            if (score > bestScore || (best == null && score == minScore)) {
                best = VarRef.IntVar(v)
                bestScore = score
            }
        },
    )
    return best
}

internal fun PropagationSession.boolOccurrenceCount(varId: Int): Int =
    if (varId < problem.numBoolVars) projection.boolOccurrenceCount(varId) else 0

internal fun PropagationSession.intOccurrenceCount(varId: Int): Int =
    projection.intOccurrences[varId].size

// Smallest remaining domain, breaking ties by largest constraint degree, then earliest visited.
internal fun PropagationSession.mostConstrainedOpenVariable(
    boolVars: IntArray? = null,
    intVars: IntArray? = null,
): VarRef? {
    var best: VarRef? = null
    var bestDom = Long.MAX_VALUE
    var bestOcc = -1
    forEachOpenVariable(
        boolVars,
        intVars,
        onBool = { v ->
            val dom = 2L
            val occ = boolOccurrenceCount(v)
            if (best == null || dom < bestDom || (dom == bestDom && occ > bestOcc)) {
                best = VarRef.Bool(v)
                bestDom = dom
                bestOcc = occ
            }
        },
        onInt = { v ->
            val dom = intDomain(v).valueCount
            val occ = intOccurrenceCount(v)
            if (best == null || dom < bestDom || (dom == bestDom && occ > bestOcc)) {
                best = VarRef.IntVar(v)
                bestDom = dom
                bestOcc = occ
            }
        },
    )
    return best
}
