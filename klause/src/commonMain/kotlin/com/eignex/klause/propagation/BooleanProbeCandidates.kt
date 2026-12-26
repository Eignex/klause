package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList

internal fun Problem.freeBooleanProbeCandidates(
    maxCandidates: Int = Int.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    startVar: Int = 0,
    wrap: Boolean = true,
): IntArray {
    if (maxCandidates <= 0 || cancellation()) return intArrayOf()
    val live = BooleanArray(numBoolVars)
    val pinned = BooleanArray(numBoolVars)
    val poll = PollStride()
    fun stopped(): Boolean {
        cancellation.charge(10L)
        return poll.due() && cancellation()
    }
    for (factor in factors) {
        if (stopped()) return intArrayOf()
        for (variable in factor.boolVars) {
            if (stopped()) return intArrayOf()
            live[variable] = true
        }
        if (factor is Clause && factor.literals.size == 1 && factor.allLiteralsBool(numBoolVars)) {
            pinned[Lit.variable(factor.literals[0])] = true
        }
    }
    var hasCandidate = false
    for (variable in live.indices) {
        if (stopped()) return intArrayOf()
        if (live[variable] && !pinned[variable]) hasCandidate = true
    }
    if (!hasCandidate || cancellation()) return intArrayOf()
    val root = if (this is BakedProblem) rootDeductions else propagate(cancellation = cancellation)
    if (root !is PropagationResult.Implied || cancellation()) return intArrayOf()
    val start = startVar.coerceIn(0, numBoolVars)
    val candidates = IntArrayList()
    for (variable in start until numBoolVars) {
        if (stopped()) break
        if (!live[variable] || pinned[variable] || root.boolValueOrNull(variable) != null) continue
        candidates.add(variable)
        if (candidates.size == maxCandidates) break
    }
    if (wrap && start > 0 && candidates.size < maxCandidates && !cancellation()) {
        for (variable in 0 until start) {
            if (stopped()) break
            if (!live[variable] || pinned[variable] || root.boolValueOrNull(variable) != null) continue
            candidates.add(variable)
            if (candidates.size == maxCandidates) break
        }
    }
    return candidates.toIntArray()
}

// A consumer that proved a failed positive literal can keep its implication without spending the second probe.
// Returns the index of the first uncompleted candidate, or `candidates.size` when all finished.
internal inline fun Problem.sweepBooleanProbes(
    candidates: IntArray,
    cancellation: ExecutionControl,
    afterPositive: (Int, PropagationResult) -> Boolean,
    afterNegative: (Int, PropagationResult, PropagationResult) -> Unit,
): Int {
    for (idx in candidates.indices) {
        if (cancellation()) return idx
        val variable = candidates[idx]
        val positive = propagate(Assumptions.None.withBool(variable, true), cancellation)
        if (!afterPositive(variable, positive)) continue
        if (cancellation()) return idx
        val negative = propagate(Assumptions.None.withBool(variable, false), cancellation)
        afterNegative(variable, positive, negative)
        if (cancellation()) return idx
    }
    return candidates.size
}
