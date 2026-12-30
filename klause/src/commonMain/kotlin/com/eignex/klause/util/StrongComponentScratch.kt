package com.eignex.klause.util

import com.eignex.util.collections.IntArrayList

internal class StrongComponentScratch(val capacity: Int) {
    val index = IntArray(capacity)
    val lowlink = IntArray(capacity)
    val onStack = BooleanArray(capacity)
    val tarjanStack = IntArray(capacity)
    val callStack = IntArray(capacity)
    val iterStack = IntArray(capacity)
    var activeTotal = -1
        private set
    var start = 0
        private set
    var depth = -1
        private set
    var stackTop = 0
        private set
    var nextIndex = 0
        private set
    var nextScc = 0
        private set
    var memberCount = 0
        private set

    fun reset(total: Int) {
        index.fill(-1, 0, total)
        onStack.fill(false, 0, total)
        beginSparse(total)
    }

    fun beginSparse(total: Int) {
        activeTotal = total
        start = 0
        depth = -1
        stackTop = 0
        nextIndex = 0
        nextScc = 0
        memberCount = 0
    }

    fun clear() {
        activeTotal = -1
    }

    @Suppress("LongParameterList")
    fun save(start: Int, depth: Int, stackTop: Int, nextIndex: Int, nextScc: Int, memberCount: Int) {
        this.start = start
        this.depth = depth
        this.stackTop = stackTop
        this.nextIndex = nextIndex
        this.nextScc = nextScc
        this.memberCount = memberCount
    }
}

// Writes the component of every node below [total] to [sccId], numbered in completion order, and returns the
// component count. [target] maps an entry of [adj] to its head node, or to a negative value when the edge is absent.
@Suppress("LongParameterList")
internal inline fun labelStrongComponents(
    adj: Array<IntArrayList>,
    total: Int,
    scratch: StrongComponentScratch,
    sccId: IntArray,
    root: () -> Unit = {},
    target: (Int) -> Int,
): Int = labelStrongComponents(
    total, scratch, sccId,
    root = root,
    first = { node -> if (adj[node].isEmpty()) -1 else 0 },
    next = { node, position -> if (position + 1 < adj[node].size) position + 1 else -1 },
    target = { node, position -> target(adj[node][position]) },
)

// The edges of a node are the cursors from [first] through [next] until a negative one, each leading to [target] unless
// that is negative. [root] runs before each search from a new root, and a caller may return out of any of the lambdas.
// Returns the number of components written in completion order (reverse topological order of the condensation DAG).
// Inline, since it runs per propagation. Iterative to avoid recursion-depth blowup on large graphs.
// Tarjan, "Depth-first search and linear graph algorithms", SIAM J. Comput. 1(2), 1972,
// https://doi.org/10.1137/0201010
@Suppress("LongParameterList")
internal inline fun labelStrongComponents(
    total: Int,
    scratch: StrongComponentScratch,
    sccId: IntArray,
    root: () -> Unit = {},
    first: (Int) -> Int,
    next: (Int, Int) -> Int,
    target: (Int, Int) -> Int,
): Int {
    scratch.reset(total)
    return resumeStrongComponents(
        total, scratch, sccId,
        stop = { false },
        root = root,
        first = first,
        next = next,
        target = target,
    )
}

// Continues a Tarjan component walk on [scratch], initializing it when inactive and saving traversal cursors
// whenever [stop] interrupts before a root or edge. Returns the component count on completion, or -1 if paused.
@Suppress("LongParameterList", "ReturnCount")
internal inline fun resumeStrongComponents(
    total: Int,
    scratch: StrongComponentScratch,
    sccId: IntArray,
    sccNodes: IntArray? = null,
    sccEnd: IntArray? = null,
    stop: () -> Boolean = { false },
    root: () -> Unit = {},
    first: (Int) -> Int,
    next: (Int, Int) -> Int,
    target: (Int, Int) -> Int,
): Int {
    if (scratch.activeTotal != total) scratch.reset(total)
    val index = scratch.index
    val lowlink = scratch.lowlink
    val onStack = scratch.onStack
    val tarjanStack = scratch.tarjanStack
    val callStack = scratch.callStack
    val iterStack = scratch.iterStack
    var start = scratch.start
    var depth = scratch.depth
    var stackTop = scratch.stackTop
    var nextIndex = scratch.nextIndex
    var nextScc = scratch.nextScc
    var memberCount = scratch.memberCount
    var entered = -1
    while (true) {
        if (depth < 0) {
            while (start < total && index[start] != -1) start++
            if (start >= total) {
                scratch.clear()
                return nextScc
            }
            if (stop()) {
                scratch.save(start, depth, stackTop, nextIndex, nextScc, memberCount)
                return -1
            }
            root()
            entered = start
            start++
        }
        while (true) {
            if (entered >= 0) {
                depth++
                callStack[depth] = entered
                iterStack[depth] = first(entered)
                index[entered] = nextIndex
                lowlink[entered] = nextIndex
                nextIndex++
                tarjanStack[stackTop++] = entered
                onStack[entered] = true
                entered = -1
            }
            val v = callStack[depth]
            var cursor = iterStack[depth]
            var w = -1
            while (w < 0 && cursor >= 0) {
                if (stop()) {
                    iterStack[depth] = cursor
                    scratch.save(start, depth, stackTop, nextIndex, nextScc, memberCount)
                    return -1
                }
                w = target(v, cursor)
                cursor = next(v, cursor)
            }
            if (w >= 0) {
                iterStack[depth] = cursor
                if (index[w] == -1) {
                    entered = w
                } else if (onStack[w] && index[w] < lowlink[v]) {
                    lowlink[v] = index[w]
                }
            } else {
                if (lowlink[v] == index[v]) {
                    while (true) {
                        val member = tarjanStack[--stackTop]
                        onStack[member] = false
                        sccId[member] = nextScc
                        if (sccNodes != null) sccNodes[memberCount++] = member
                        if (member == v) break
                    }
                    if (sccEnd != null) sccEnd[nextScc] = memberCount
                    nextScc++
                }
                depth--
                if (depth < 0) break
                val parent = callStack[depth]
                if (lowlink[v] < lowlink[parent]) lowlink[parent] = lowlink[v]
            }
        }
    }
}
