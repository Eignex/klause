package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

// Pinning `p` and observing a forced `q` proves `p -> q`. Presolve may rewrite with the graph; local search and
// LP use it only as a hint.
internal fun Problem.propagatedImplicationGraph(
    maxCandidates: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Array<IntArray> {
    val adjacency = Array(2 * numBoolVars) { IntArrayList() }
    forEachPropagatedImplication(maxCandidates, cancellation) { from, to -> adjacency[from].add(to) }
    return Array(adjacency.size) { adjacency[it].toIntArray() }
}

internal fun Problem.forEachPropagatedImplication(
    maxCandidates: Int,
    cancellation: ExecutionControl,
    addEdge: (Int, Int) -> Unit,
) {
    sweepBooleanProbes(freeBooleanProbeCandidates(maxCandidates, cancellation), cancellation, { variable, positive ->
        positive.recordImplications(variable, value = true, cancellation, addEdge)
        true
    }) { variable, _, negative ->
        negative.recordImplications(variable, value = false, cancellation, addEdge)
    }
}

private fun PropagationResult.recordImplications(
    variable: Int,
    value: Boolean,
    cancellation: ExecutionControl,
    addEdge: (Int, Int) -> Unit,
) {
    if (this !is PropagationResult.Implied) return
    recordBooleanProbeImplications(variable, value, boolKeys, boolValues, cancellation, addEdge)
}

internal fun recordBooleanProbeImplications(
    variable: Int,
    value: Boolean,
    keys: IntArray,
    values: BooleanArray,
    cancellation: ExecutionControl,
    addEdge: (Int, Int) -> Unit,
) {
    val from = Lit.make(variable, value)
    for (k in keys.indices) {
        cancellation.charge(10L)
        if (cancellation()) return
        val other = keys[k]
        if (other != variable) addEdge(from, Lit.make(other, values[k]))
    }
}
