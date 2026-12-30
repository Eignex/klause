package com.eignex.klause.propagation.factor.circuit.internals

import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList

// Leave room for the array header on runtimes that cannot allocate Int.MAX_VALUE elements.
private const val MAX_SOURCE_SLOTS = Int.MAX_VALUE - 8

// Sparse graphs use compressed predecessor rows. Dense graphs probe the domains of unseen sources.
internal class CandidateArcs(private val succ: IntArray) : CpGate() {
    private val n = succ.size
    private val head = IntArray(n + 1)
    private val cursor = IntArray(n)
    private var sources = IntArray(n)
    private var implicitReverse = false
    private val frontier = Frontier(n)

    val pred = IntArray(n)
    val claimedTargets = IntArrayList()
    private var dominators: DominatorScratch? = null

    fun dominatorScratch(): DominatorScratch = dominators ?: DominatorScratch(n).also { dominators = it }

    fun indexReversed(state: PropagationState) {
        implicitReverse = useImplicitReverse(state)
        if (implicitReverse) return
        head.fill(0)
        forEachArc(state) { _, target -> head[target + 1]++ }
        for (u in succ.indices) {
            state.finiteWork.check()
            cursor[u] = head[u]
            head[u + 1] += head[u]
        }
        if (sources.size < head[n]) sources = IntArray(head[n])
        forEachArc(state) { source, target -> sources[cursor[target]++] = source }
    }

    private fun useImplicitReverse(state: PropagationState): Boolean {
        // Domains are clipped to the nodes. Their total bounds every prefix, including any self-loops.
        var values = 0L
        for (v in succ) {
            state.finiteWork.check()
            values += state.intDomains[v].valueCount
            if (values > MAX_SOURCE_SLOTS) return true
        }
        // Prefer probing when even a full scan visits no more pairs than the two indexing passes.
        return n.toLong() * n <= 2 * values
    }

    private inline fun forEachArc(state: PropagationState, visit: (Int, Int) -> Unit) {
        for (i in succ.indices) {
            state.intDomains[succ[i]].values.forEachValue { j ->
                state.finiteWork.check()
                if (j != i.toLong() && j in 0 until n) visit(i, j.toInt())
            }
        }
    }

    // The returned array is owned by this instance and overwritten on the next walk.
    fun reached(state: PropagationState, root: Int, forward: Boolean): BooleanArray {
        if (!forward && implicitReverse) return reachedImplicitly(state, root)
        return reachedNodesInto(frontier, root) { u, f ->
            state.finiteWork.check()
            if (forward) {
                state.intDomains[succ[u]].values.forEachValue { t ->
                    state.finiteWork.check()
                    if (t in 0 until n) f.visit(t.toInt())
                }
            } else {
                for (k in head[u] until head[u + 1]) {
                    state.finiteWork.check()
                    f.visit(sources[k])
                }
            }
        }
    }

    private fun reachedImplicitly(state: PropagationState, root: Int): BooleanArray {
        // The root scans all nodes. Later expansions only need sources still outside the reached set.
        var remaining = n
        return reachedNodesInto(frontier, root) { target, f ->
            var kept = 0
            for (k in 0 until remaining) {
                state.finiteWork.check()
                val source = if (target == root) k else cursor[k]
                if (source == root) continue
                if (target.toLong() in state.intDomains[succ[source]]) {
                    f.visit(source)
                } else {
                    cursor[kept++] = source
                }
            }
            remaining = kept
        }
    }
}

internal class DominatorScratch(n: Int) {
    private val total = n + 1
    val succAdj = Array(total) { IntArrayList() }
    val predAdj = Array(total) { IntArrayList() }
    val order = IntArrayList()
    val visited = BooleanArray(total)
    val stack = IntArrayList()
    val iter = IntArray(total)
    val rpoNum = IntArray(total)
    val idom = IntArray(total)
    val dvals = IntArrayList()
    val cutCache = arrayOfNulls<IntArray>(n)
    val cutComputed = BooleanArray(n)
    val cutTouched = IntArrayList()

    fun clearGraph() {
        for (u in 0 until total) {
            succAdj[u].clear()
            predAdj[u].clear()
        }
    }

    fun clearCuts() {
        for (k in 0 until cutTouched.size) {
            val y = cutTouched[k]
            cutComputed[y] = false
            cutCache[y] = null
        }
        cutTouched.clear()
    }
}

internal inline fun PropagationState.withChangedArcs(
    factorId: Int,
    succ: IntArray,
    propagate: (CandidateArcs) -> Boolean,
): Boolean {
    val arcs = (refPayload[factorId] as? CandidateArcs) ?: CandidateArcs(succ).also { refPayload[factorId] = it }
    if (cpGateShouldSkip(factorId)) return true
    return try {
        propagate(arcs)
    } catch (interrupted: FinitePropagationInterrupted) {
        // The gate consumed its events before the scan, which may have stopped before moving any domain.
        arcs.started = false
        throw interrupted
    }
}

internal class Frontier(n: Int) {
    val seen = BooleanArray(n)
    val pending = IntArrayList()

    fun reset() {
        seen.fill(false)
        pending.clear()
    }

    fun visit(node: Int) {
        if (seen[node]) return
        seen[node] = true
        pending.add(node)
    }
}

internal inline fun reachedNodesInto(
    frontier: Frontier,
    root: Int,
    expand: (node: Int, frontier: Frontier) -> Unit,
): BooleanArray {
    frontier.reset()
    frontier.visit(root)
    var expanded = 0
    while (!frontier.pending.isEmpty()) {
        if (expanded + frontier.pending.size == frontier.seen.size) break
        expanded++
        val last = frontier.pending.size - 1
        val node = frontier.pending[last]
        frontier.pending.truncateTo(last)
        expand(node, frontier)
    }
    return frontier.seen
}

internal inline fun reachedNodes(n: Int, root: Int, expand: (node: Int, frontier: Frontier) -> Unit): BooleanArray =
    reachedNodesInto(Frontier(n), root, expand)

// The nodes, in tour order, of the first cycle of fixed successors shorter than limit, or null. A node fixed to
// itself is a cycle of one only with selfLoops.
internal fun shortFixedCycle(state: PropagationState, succ: IntArray, limit: Int, selfLoops: Boolean): IntArray? {
    val n = succ.size
    val visited = BooleanArray(n)
    val posOnPath = IntArray(n) { -1 }
    val path = IntArrayList()
    for (start in 0 until n) {
        path.clear()
        var cur = start
        while (!visited[cur] && posOnPath[cur] < 0) {
            val d = state.intDomains[succ[cur]]
            if (d.min != d.max || d.min !in 0 until n || (!selfLoops && d.min == cur.toLong())) break
            posOnPath[cur] = path.size
            path.add(cur)
            cur = d.min.toInt()
        }
        val cycleStart = posOnPath[cur]
        if (cycleStart >= 0 && path.size - cycleStart < limit) {
            return IntArray(path.size - cycleStart) { path[cycleStart + it] }
        }
        for (k in 0 until path.size) {
            visited[path[k]] = true
            posOnPath[path[k]] = -1
        }
    }
    return null
}
