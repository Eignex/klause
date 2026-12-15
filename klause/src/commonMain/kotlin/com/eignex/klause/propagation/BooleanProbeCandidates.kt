package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.IntArrayList

internal fun Problem.freeBooleanProbeCandidates(
    maxCandidates: Int,
    cancellation: ExecutionControl,
    onIncomplete: (() -> Unit)? = null,
): IntArray {
    fun cancelled(): Boolean = cancellation().also { if (it) onIncomplete?.invoke() }
    if (maxCandidates <= 0 || cancelled()) return intArrayOf()
    val live = BooleanArray(numBoolVars)
    val pinned = BooleanArray(numBoolVars)
    val poll = PollStride()
    fun stopped(): Boolean {
        cancellation.charge(10L)
        return poll.due() && cancelled()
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
    if (!hasCandidate || cancelled()) return intArrayOf()
    val root = if (this is BakedProblem) rootDeductions else propagate(cancellation = cancellation)
    if (root !is PropagationResult.Implied || cancelled()) return intArrayOf()
    val candidates = IntArrayList()
    for (variable in live.indices) {
        if (stopped()) break
        if (!live[variable] || pinned[variable] || root.boolValueOrNull(variable) != null) continue
        candidates.add(variable)
        if (candidates.size == maxCandidates) break
    }
    return candidates.toIntArray()
}

// A consumer that proved a failed positive literal can keep its implication without spending the second probe.
internal inline fun Problem.sweepBooleanProbes(
    candidates: IntArray,
    cancellation: ExecutionControl,
    afterPositive: (Int, PropagationResult) -> Boolean,
    noinline onIncomplete: (() -> Unit)? = null,
    afterNegative: (Int, PropagationResult, PropagationResult) -> Unit,
) {
    for (variable in candidates) {
        if (cancellation()) break
        val positive = runRootPropagation(
            this, Assumptions.None.withBool(variable, true), cancellation,
            skipExpensiveBake = false, onIncomplete = onIncomplete,
        ) ?: break
        if (!afterPositive(variable, positive)) continue
        if (cancellation()) break
        val negative = runRootPropagation(
            this, Assumptions.None.withBool(variable, false), cancellation,
            skipExpensiveBake = false, onIncomplete = onIncomplete,
        ) ?: break
        afterNegative(variable, positive, negative)
    }
}
