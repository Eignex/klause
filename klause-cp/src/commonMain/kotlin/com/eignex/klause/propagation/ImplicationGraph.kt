package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

// Pinning `p` and observing a forced `q` proves `p -> q`. Presolve may rewrite with the graph; local search and
// LP use it only as a hint.
@InternalKlauseApi
fun Problem.propagatedImplicationGraph(
    maxCandidates: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Array<IntArray> {
    val adjacency = arrayOfNulls<IntArrayList>(2 * numBoolVars)
    forEachPropagatedImplication(maxCandidates, cancellation) { from, to ->
        (adjacency[from] ?: IntArrayList().also { adjacency[from] = it }).add(to)
    }
    return Array(adjacency.size) { adjacency[it]?.toIntArray() ?: emptyIntArray() }
}

// Returns -1 when all candidates completed, or the next uncompleted Boolean variable id on cancellation.
@InternalKlauseApi
fun Problem.forEachPropagatedImplication(
    maxCandidates: Int = Int.MAX_VALUE,
    cancellation: ExecutionControl,
    startVar: Int = 0,
    wrap: Boolean = true,
    addEdge: (Int, Int) -> Unit,
): Int {
    val candidates = freeBooleanProbeCandidates(maxCandidates, cancellation, startVar, wrap)
    if (cancellation()) return startVar.coerceIn(0, numBoolVars)
    val completed = sweepBooleanProbes(candidates, cancellation, { variable, positive ->
        positive.recordImplications(variable, value = true, cancellation, addEdge)
        true
    }) { variable, _, negative ->
        negative.recordImplications(variable, value = false, cancellation, addEdge)
    }
    return if (completed < candidates.size) candidates[completed] else -1
}

private fun PropagationResult.recordImplications(
    variable: Int,
    value: Boolean,
    cancellation: ExecutionControl,
    addEdge: (Int, Int) -> Unit,
) {
    if (this !is PropagationResult.Implied) return
    val from = Lit.make(variable, value)
    for (k in boolKeys.indices) {
        if (cancellation.stoppedAfter(10L)) return
        val other = boolKeys[k]
        if (other != variable) addEdge(from, Lit.make(other, boolValues[k]))
    }
}
