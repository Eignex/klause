package com.eignex.klause.util

import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact

// Exact minimum-cost bipartite assignment over `Long` costs, the AllDifferent Lagrangian subproblem: each of
// `numVars` variables takes a distinct value from `0 until numValues` among the options given by `addOption`.
//
// Solved as successive-shortest-paths min-cost flow with SPFA (Bellman–Ford queue), so the negative option costs
// Lagrangian multipliers produce are handled directly. An overflow surfaces as `CheckedLongOverflowException`,
// for the caller to skip the bound at this node.
internal class MinCostAssignment(private val numVars: Int, numValues: Int, edges: Edges) {
    constructor(numVars: Int, numValues: Int, optionCount: Int = 0) :
        this(numVars, numValues, Edges(numVars + numValues + optionCount))

    // One block owns the buffers until solve returns. The result owns its assignment.
    class Edges(edgePairs: Int) {
        val to = IntArrayList(2 * edgePairs)
        val cap = IntArrayList(2 * edgePairs)
        val cost = LongArrayList(2 * edgePairs)
        val nextEdge = IntArrayList(2 * edgePairs)
    }

    private val source = 0
    private val sink = 1
    private val nodeCount = 2 + numVars + numValues

    private fun varNode(i: Int) = 2 + i
    private fun valueNode(j: Int) = 2 + numVars + j

    // Residual graph as parallel edge arrays; edge e and e xor 1 are forward/back partners.
    private val to = edges.to
    private val cap = edges.cap
    private val cost = edges.cost
    private val nextEdge = edges.nextEdge
    private val head = IntArray(nodeCount) { -1 }

    init {
        to.clear()
        cap.clear()
        cost.clear()
        nextEdge.clear()
        for (i in 0 until numVars) addEdge(source, varNode(i), 1, 0L)
        for (j in 0 until numValues) addEdge(valueNode(j), sink, 1, 0L)
    }

    private fun addEdge(u: Int, v: Int, capacity: Int, edgeCost: Long) {
        val reverseCost = subExact(0L, edgeCost)
        to.add(v)
        cap.add(capacity)
        cost.add(edgeCost)
        nextEdge.add(head[u])
        head[u] = to.size - 1
        to.add(u)
        cap.add(0)
        cost.add(reverseCost)
        nextEdge.add(head[v])
        head[v] = to.size - 1
    }

    fun addOption(varIdx: Int, valueIdx: Int, optionCost: Long) {
        addEdge(varNode(varIdx), valueNode(valueIdx), 1, optionCost)
    }

    class Result(val feasible: Boolean, val cost: Long, val assignedValue: IntArray) {
        companion object {
            fun infeasible(): Result = Result(false, 0L, emptyIntArray())
        }
    }

    // Infeasible when fewer than numVars variables can be matched, which proves an AllDifferent node infeasible.
    fun solve(): Result {
        var total = 0L
        val path = PathScratch(nodeCount)
        repeat(numVars) {
            if (!shortestPath(path)) return Result.infeasible()
            total = addExact(total, path.dist[sink])
            var v = sink
            while (v != source) {
                val e = path.prevEdge[v]
                cap[e] = cap[e] - 1
                cap[e xor 1] = cap[e xor 1] + 1
                v = to[e xor 1]
            }
        }
        // Recover: a variable→value forward edge carrying flow has residual capacity 0.
        val assigned = IntArray(numVars) { -1 }
        for (i in 0 until numVars) {
            var e = head[varNode(i)]
            while (e != -1) {
                val target = to[e]
                if (target != source && cap[e] == 0 && (e and 1) == 0) {
                    assigned[i] = target - (2 + numVars)
                    break
                }
                e = nextEdge[e]
            }
        }
        return Result(true, total, assigned)
    }

    private class PathScratch(nodeCount: Int) {
        val prevEdge = IntArray(nodeCount)
        val dist = LongArray(nodeCount)
        val reached = BooleanArray(nodeCount)
        val inQueue = BooleanArray(nodeCount)
        val queue = IntArrayDeque(nodeCount)
    }

    private fun shortestPath(path: PathScratch): Boolean = with(path) {
        // A completed traversal drains the queue and clears every inQueue flag. Only reached
        // authorizes reading a distance or predecessor from this augmentation.
        reached.fill(false)
        dist[source] = 0L
        reached[source] = true
        queue.addLast(source)
        inQueue[source] = true
        while (queue.isNotEmpty()) {
            val u = queue.removeFirst()
            inQueue[u] = false
            val du = dist[u]
            var e = head[u]
            while (e != -1) {
                if (cap[e] > 0) {
                    val nd = addExact(du, cost[e])
                    if (!reached[to[e]] || nd < dist[to[e]]) {
                        dist[to[e]] = nd
                        reached[to[e]] = true
                        prevEdge[to[e]] = e
                        if (!inQueue[to[e]]) {
                            queue.addLast(to[e])
                            inQueue[to[e]] = true
                        }
                    }
                }
                e = nextEdge[e]
            }
        }
        reached[sink]
    }
}
