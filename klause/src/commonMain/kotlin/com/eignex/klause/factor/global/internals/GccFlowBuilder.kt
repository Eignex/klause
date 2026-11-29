package com.eignex.klause.factor.global.internals

import com.eignex.klause.propagation.FinitePropagationWork
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevIntArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

private const val REPAIR_POLL_INTERVAL = 1024

// Edges come in forward/reverse pairs: even indices are forward edges, odd ones their residual reverses.
// Their residual capacities sum to the current capacity, and the reverse capacity is the forward flow.
//
// Rebuilds refill primitive storage. A frozen graph spans the root domains and trails residual capacities,
// including the zero capacity of a blocked choice and the live capacities of the count arcs.
internal class GccFlowBuilder(private val work: FinitePropagationWork) {
    private var adj: Array<IntArrayList> = emptyArray()
    private var edgeTo = emptyIntArray()
    private var cap = emptyIntArray()
    private var edgeCount = 0

    // Non-null once frozen; capGet and capSet route through it so the flow rolls back with the trail.
    private var revCap: RevIntArray? = null

    var coverResidual: GccCoverResidual? = null
        private set

    var numNodes: Int = 0
        private set

    private var parentEdge = emptyIntArray()
    private var bfsQueue = emptyIntArray()
    private var level = emptyIntArray()
    private var edgeIter = emptyIntArray()

    private fun capGet(e: Int): Int = revCap?.get(e) ?: cap[e]

    private fun capSet(e: Int, v: Int) {
        val r = revCap
        if (r != null) {
            r[e] = v
            val cover = coverResidual
            if (cover != null && cover.observes(e)) cover.recordChoiceFlow(edgeTo[e xor 1], edgeTo[e], v)
        } else {
            cap[e] = v
        }
    }

    fun reset(nodes: Int) {
        if (adj.size < nodes) {
            val old = adj
            adj = Array(nodes) { if (it < old.size) old[it] else IntArrayList() }
        }
        if (parentEdge.size < nodes) {
            parentEdge = IntArray(nodes)
            bfsQueue = IntArray(nodes)
            level = IntArray(nodes)
            edgeIter = IntArray(nodes)
        }
        for (i in 0 until nodes) adj[i].clear()
        edgeCount = 0
        revCap = null
        coverResidual = null
        numNodes = nodes
    }

    fun freeze(state: PropagationState, choices: IntArray, replay: GccAssignmentReplay, variableCounts: Boolean) {
        val r = RevIntArray(state, edgeCount)
        for (e in 0 until edgeCount) r[e] = cap[e]
        revCap = r
        if (variableCounts) {
            coverResidual =
                GccCoverResidual.create(state, replay.supply.size, replay.minimum.size, replay.aboveMinimum[0], choices)
                    ?.also { it.initialize(this) }
        }
    }

    val frozen: Boolean get() = revCap != null

    fun capacity(edge: Int): Int = capGet(edge) + capGet(edge xor 1)

    fun growCapacity(edge: Int, capacity: Int) {
        if (capacity > capacity(edge)) capSet(edge, capacity - capGet(edge xor 1))
    }

    fun hasResidual(edge: Int): Boolean = capGet(edge) > 0

    // Move assignments already using this value from the shared drain to the value's own demand.
    fun fillMinimum(minimum: Int, aboveMinimum: Int, remainingTotal: Int) {
        val moved = minOf(capGet(minimum), capGet(aboveMinimum xor 1))
        if (moved == 0) return
        push(minimum, moved)
        push(aboveMinimum xor 1, moved)
        push(remainingTotal xor 1, moved)
    }

    fun resetFlow() {
        for (e in 0 until edgeCount step 2) {
            val carried = capGet(e + 1)
            if (carried == 0) continue
            capSet(e, capGet(e) + carried)
            capSet(e + 1, 0)
        }
    }

    // Repair a displaced unit along a residual cycle. Bulk displacement uses the blocking-flow
    // solve instead of searching the graph separately for each unit.
    fun setCapacity(edge: Int, capacity: Int): Boolean {
        val reverse = edge xor 1
        var carried = capGet(reverse)
        if (carried > capacity) {
            if (carried - capacity > 1 || !rerouteUnit(edgeTo[reverse], edgeTo[edge], edge)) return false
            carried = capacity
            capSet(reverse, capacity)
        }
        capSet(edge, capacity - carried)
        return true
    }

    private fun prepareRepair(source: Int) {
        var from = 0
        while (from < numNodes) {
            val count = minOf(numNodes - from, REPAIR_POLL_INTERVAL)
            work.checkNow(count)
            parentEdge.fill(-1, from, from + count)
            from += count
        }
        parentEdge[source] = -2
    }

    fun repairChoice(replay: GccAssignmentReplay, variable: Int, value: Int, choice: Int): Boolean {
        val cover = coverResidual ?: return setCapacity(choice, 0)
        val source = edgeTo[choice xor 1]
        prepareRepair(source)
        if (!cover.findChoiceRepair(
                this, replay.aboveMinimum, variable, value, parentEdge, bfsQueue, work,
            )
        ) return false
        pushRepairPath(source, edgeTo[choice])
        capSet(choice xor 1, 0)
        capSet(choice, 0)
        return true
    }

    private fun rerouteUnit(s: Int, t: Int, ex: Int): Boolean {
        prepareRepair(s)
        val parent = parentEdge
        val q = bfsQueue
        var h = 0
        var tl = 0
        q[tl++] = s
        var found = false
        var inspected = 0
        while (h < tl && !found) {
            val u = q[h++]
            val neigh = adj[u]
            for (k in 0 until neigh.size) {
                if (++inspected == REPAIR_POLL_INTERVAL) {
                    work.checkNow(inspected)
                    inspected = 0
                }
                val e = neigh[k]
                if (e == ex || e == (ex xor 1)) continue
                val v = edgeTo[e]
                if (parent[v] != -1 || capGet(e) <= 0) continue
                parent[v] = e
                if (v == t) {
                    found = true
                    break
                }
                q[tl++] = v
            }
        }
        if (inspected > 0) work.checkNow(inspected)
        if (!found) return false
        pushRepairPath(s, t)
        return true
    }

    private fun pushRepairPath(source: Int, target: Int) {
        // The search is read-only. Applying its cycle must leave every residual pair in balance.
        var cur = target
        while (cur != source) {
            val e = parentEdge[cur]
            push(e, 1)
            cur = edgeTo[e xor 1]
        }
    }

    fun seedAssignment(replay: GccAssignmentReplay, variable: Int, value: Int, choice: Int) {
        val supply = replay.supply[variable]
        if (capGet(supply) == 0 || capGet(choice) == 0) return
        val minimum = replay.minimum[value]
        if (minimum >= 0 && capGet(minimum) > 0) {
            push(minimum, 1)
        } else {
            val aboveMinimum = replay.aboveMinimum[value]
            val remainingTotal = replay.remainingTotal
            if (remainingTotal < 0 || capGet(aboveMinimum) == 0 || capGet(remainingTotal) == 0) return
            push(aboveMinimum, 1)
            push(remainingTotal, 1)
        }
        push(supply, 1)
        push(choice, 1)
    }

    fun withdrawChoice(replay: GccAssignmentReplay, variable: Int, value: Int, choice: Int) {
        val reverse = choice xor 1
        if (capGet(reverse) > 0) {
            val surplus = replay.aboveMinimum[value] xor 1
            // Removing a complete path keeps the remaining flow feasible at its reduced value.
            if (capGet(surplus) > 0) {
                push(surplus, 1)
                push(replay.remainingTotal xor 1, 1)
            } else {
                push(replay.minimum[value] xor 1, 1)
            }
            push(replay.supply[variable] xor 1, 1)
            capSet(reverse, 0)
        }
        blockUnassignedChoice(variable, value, choice)
    }

    fun blockUnassignedChoice(variable: Int, value: Int, choice: Int) {
        capSet(choice, 0)
        coverResidual?.exclude(variable, value)
    }

    private fun push(edge: Int, amount: Int) {
        capSet(edge, capGet(edge) - amount)
        capSet(edge xor 1, capGet(edge xor 1) + amount)
    }

    fun addEdge(u: Int, v: Int, c: Int): Int {
        val eIdx = edgeCount
        if (eIdx == edgeTo.size) {
            val capacity = maxOf(8, 2 * eIdx)
            edgeTo = edgeTo.copyOf(capacity)
            cap = cap.copyOf(capacity)
        }
        edgeTo[eIdx] = v
        cap[eIdx] = c
        adj[u].add(eIdx)
        edgeTo[eIdx + 1] = u
        cap[eIdx + 1] = 0
        adj[v].add(eIdx + 1)
        edgeCount += 2
        return eIdx
    }

    fun flowOf(eIdx: Int): Int = if (eIdx % 2 == 0) capGet(eIdx + 1) else -capGet(eIdx)

    fun residualReachable(source: Int): BooleanArray {
        val seen = BooleanArray(numNodes)
        val queue = IntArray(numNodes)
        var qHead = 0
        var qTail = 0
        seen[source] = true
        queue[qTail++] = source
        while (qHead < qTail) {
            val u = queue[qHead++]
            val neigh = adj[u]
            for (i in 0 until neigh.size) {
                val eIdx = neigh[i]
                if (capGet(eIdx) <= 0) continue
                val v = edgeTo[eIdx]
                if (!seen[v]) {
                    seen[v] = true
                    queue[qTail++] = v
                }
            }
        }
        return seen
    }

    // O(V²E) in general and near O(E√V) on unit-capacity matching graphs. Any maximum flow serves the
    // residual-SCC filtering that reads the result.
    // Dinitz, "Algorithm for solution of a problem of maximum flow in networks with power estimation",
    // Soviet Math. Doklady 11, 1970.
    fun maxFlow(source: Int, sink: Int, required: Int, repairing: Boolean): Int {
        var total = 0
        val srcAdj = adj[source]
        for (k in 0 until srcAdj.size) total += flowOf(srcAdj[k])
        val level = this.level
        val iter = edgeIter
        val queue = bfsQueue
        while (total < required) {
            level.fill(-1, 0, numNodes)
            level[source] = 0
            var qHead = 0
            var qTail = 0
            queue[qTail++] = source
            // By the first sink discovery, every vertex in the preceding layer has a level.
            while (qHead < qTail && level[sink] < 0) {
                val u = queue[qHead++]
                val neigh = adj[u]
                for (k in 0 until neigh.size) {
                    if (repairing) work.check()
                    val eIdx = neigh[k]
                    if (capGet(eIdx) <= 0) continue
                    val v = edgeTo[eIdx]
                    if (level[v] < 0) {
                        level[v] = level[u] + 1
                        queue[qTail++] = v
                    }
                }
            }
            if (level[sink] < 0) break
            iter.fill(0, 0, numNodes)
            while (total < required) {
                val pushed = blockingDfs(source, sink, required - total, level, iter, repairing)
                if (pushed == 0) break
                total += pushed
            }
        }
        return total
    }

    // The per-node cursor skips edges exhausted this phase, keeping the blocking flow linear in the edges.
    // Recursion depth is the level-graph height, a handful for the matching graph.
    private fun blockingDfs(u: Int, sink: Int, limit: Int, level: IntArray, iter: IntArray, repairing: Boolean): Int {
        if (u == sink) return limit
        if (level[u] == level[sink]) return 0
        val neigh = adj[u]
        while (iter[u] < neigh.size) {
            if (repairing) work.check()
            val eIdx = neigh[iter[u]]
            val v = edgeTo[eIdx]
            val ce = capGet(eIdx)
            if (ce > 0 && level[v] == level[u] + 1) {
                val pushed = blockingDfs(v, sink, minOf(limit, ce), level, iter, repairing)
                if (pushed > 0) {
                    capSet(eIdx, capGet(eIdx) - pushed)
                    capSet(eIdx xor 1, capGet(eIdx xor 1) + pushed)
                    return pushed
                }
            }
            iter[u]++
        }
        return 0
    }

    private var sccIndex = emptyIntArray()
    private var sccLow = emptyIntArray()
    private var sccOnStack = BooleanArray(0)
    private var sccStk = emptyIntArray()
    private var sccCall = emptyIntArray()
    private var sccIter = emptyIntArray()

    // Iterative index/lowlink pass straight over the residual edges: materializing an adjacency would be a top
    // cost on cardinality-heavy propagation. Callers read the partition only, not label values.
    // Tarjan, "Depth-first search and linear graph algorithms", SIAM J. Comput. 1(2), 1972,
    // https://doi.org/10.1137/0201010
    fun computeSccResidual(limit: Int, sccId: IntArray) {
        if (sccIndex.size < limit) {
            sccIndex = IntArray(limit)
            sccLow = IntArray(limit)
            sccOnStack = BooleanArray(limit)
            sccStk = IntArray(limit)
            sccCall = IntArray(limit)
            sccIter = IntArray(limit)
        }
        val index = sccIndex
        val low = sccLow
        val onStack = sccOnStack
        val stk = sccStk
        val call = sccCall
        val iter = sccIter
        for (i in 0 until limit) {
            index[i] = -1
            onStack[i] = false
            sccId[i] = -1
        }
        var stackTop = 0
        var nextIndex = 0
        var nextScc = 0
        for (start in 0 until limit) {
            if (index[start] != -1) continue
            var depth = 0
            call[0] = start
            iter[0] = 0
            index[start] = nextIndex
            low[start] = nextIndex
            nextIndex++
            stk[stackTop++] = start
            onStack[start] = true
            while (depth >= 0) {
                val v = call[depth]
                val neigh = adj[v]
                var it = iter[depth]
                var w = -1
                while (it < neigh.size) {
                    val e = neigh[it]
                    val t = edgeTo[e]
                    if (t < limit && capGet(e) > 0) {
                        w = t
                        break
                    }
                    it++
                }
                if (w >= 0) {
                    iter[depth] = it + 1
                    if (index[w] == -1) {
                        depth++
                        call[depth] = w
                        iter[depth] = 0
                        index[w] = nextIndex
                        low[w] = nextIndex
                        nextIndex++
                        stk[stackTop++] = w
                        onStack[w] = true
                    } else if (onStack[w] && index[w] < low[v]) {
                        low[v] = index[w]
                    }
                } else {
                    if (low[v] == index[v]) {
                        while (true) {
                            val x = stk[--stackTop]
                            onStack[x] = false
                            sccId[x] = nextScc
                            if (x == v) break
                        }
                        nextScc++
                    }
                    depth--
                    if (depth >= 0) {
                        val p = call[depth]
                        if (low[v] < low[p]) low[p] = low[v]
                    }
                }
            }
        }
    }
}
