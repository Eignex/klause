package com.eignex.klause.factor.global.internals

import com.eignex.util.collections.IntArrayList

internal class StrongComponentScratch(val capacity: Int) {
    val index = IntArray(capacity)
    val lowlink = IntArray(capacity)
    val onStack = BooleanArray(capacity)
    val tarjanStack = IntArray(capacity)
    val callStack = IntArray(capacity)
    val iterStack = IntArray(capacity)
}

// Writes the component of every node below [total] to [sccId], numbered in completion order. [target] maps an entry
// of [adj] to its head node, or to a negative value when the edge is absent. Inline, since it runs per propagation.
// Iterative to avoid recursion-depth blowup on large graphs.
// Tarjan, "Depth-first search and linear graph algorithms", SIAM J. Comput. 1(2), 1972,
// https://doi.org/10.1137/0201010
internal inline fun labelStrongComponents(
    adj: Array<IntArrayList>,
    total: Int,
    scratch: StrongComponentScratch,
    sccId: IntArray,
    target: (Int) -> Int,
) {
    val index = scratch.index
    index.fill(-1, 0, total)
    val lowlink = scratch.lowlink
    val onStack = scratch.onStack
    onStack.fill(false, 0, total)
    val tarjanStack = scratch.tarjanStack
    var stackTop = 0
    var nextIndex = 0
    var nextScc = 0
    val callStack = scratch.callStack
    val iterStack = scratch.iterStack
    for (start in 0 until total) {
        if (index[start] != -1) continue
        var depth = 0
        callStack[depth] = start
        iterStack[depth] = 0
        index[start] = nextIndex
        lowlink[start] = nextIndex
        nextIndex++
        tarjanStack[stackTop++] = start
        onStack[start] = true
        while (depth >= 0) {
            val v = callStack[depth]
            val neigh = adj[v]
            var it = iterStack[depth]
            var w = -1
            while (w < 0 && it < neigh.size) w = target(neigh[it++])
            if (w >= 0) {
                iterStack[depth] = it
                if (index[w] == -1) {
                    depth++
                    callStack[depth] = w
                    iterStack[depth] = 0
                    index[w] = nextIndex
                    lowlink[w] = nextIndex
                    nextIndex++
                    tarjanStack[stackTop++] = w
                    onStack[w] = true
                } else if (onStack[w] && index[w] < lowlink[v]) {
                    lowlink[v] = index[w]
                }
            } else {
                if (lowlink[v] == index[v]) {
                    while (true) {
                        val member = tarjanStack[--stackTop]
                        onStack[member] = false
                        sccId[member] = nextScc
                        if (member == v) break
                    }
                    nextScc++
                }
                depth--
                if (depth >= 0) {
                    val parent = callStack[depth]
                    if (lowlink[v] < lowlink[parent]) lowlink[parent] = lowlink[v]
                }
            }
        }
    }
}
