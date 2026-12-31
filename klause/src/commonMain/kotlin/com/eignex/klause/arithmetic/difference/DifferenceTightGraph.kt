package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StrongComponentScratch
import com.eignex.klause.util.walkStrongComponents
import com.eignex.util.collections.IntArrayList

// Maintained zero-reduced-weight active subgraph `G_0` (excluding self-loops) for the scaled `Long` lane.
// Tracks both outgoing and incoming tight-edge lists and the dense core of nodes having at least one edge
// in each direction, so SCC rebuilds traverse only tight core edges without per-edge tightness arithmetic.
@Suppress("TooManyFunctions")
internal class DifferenceTightGraph(private val numNodes: Int, edgeCapacity: Int) {
    val outHead = IntArray(numNodes) { -1 }
    var outNext = IntArray(edgeCapacity) { -1 }
        private set
    private var outPrev = IntArray(edgeCapacity) { -1 }
    val inHead = IntArray(numNodes) { -1 }
    private var inNext = IntArray(edgeCapacity) { -1 }
    private var inPrev = IntArray(edgeCapacity) { -1 }
    private var member = BooleanArray(edgeCapacity)
    val coreNodes = IntArray(numNodes)
    private val corePos = IntArray(numNodes) { -1 }
    var coreCount: Int = 0
        private set

    fun contains(edge: Int): Boolean = member[edge]

    // Seeds this tight graph from `activeTrail[startPos until activeTrail.size]`, returning the next
    // unread trail position on interruption or `activeTrail.size` on completion.
    @Suppress("LongParameterList", "ReturnCount")
    fun seedFromActive(
        activeTrail: IntArrayList,
        startPos: Int,
        source: IntArray,
        target: IntArray,
        strict: BooleanArray,
        hasStrict: Boolean,
        lane: LongDifferenceLane,
        stop: ExecutionControl,
    ): Int {
        val potential = lane.potential
        val weights = lane.weights
        val eps = lane.potentialEps
        val accounting = stop.accounting
        val total = activeTrail.size
        var pos = startPos
        var budget = stop.unmeteredSteps()
        var budgetStart = budget
        while (pos < total) {
            if (budget > 0) {
                budget--
            } else {
                if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                if (stop()) return pos
                budget = stop.unmeteredSteps()
                budgetStart = budget
            }
            accounting?.charge(1)
            val edge = activeTrail[pos++]
            val u = source[edge]
            val v = target[edge]
            if (u == v) continue
            val pu = potential[u]
            val w = weights[edge]
            val sum = pu + w
            val tight = sum == potential[v] && !addOverflows(pu, w) &&
                (!hasStrict || isEpsTight(strict[edge], eps[u], eps[v]))
            if (tight) link(edge, u, v)
        }
        if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
        return pos
    }

    fun grow(nextSize: Int) {
        val prevSize = member.size
        member = member.copyOf(nextSize)
        outNext = IntArray(nextSize) { if (it < prevSize) outNext[it] else -1 }
        outPrev = IntArray(nextSize) { if (it < prevSize) outPrev[it] else -1 }
        inNext = IntArray(nextSize) { if (it < prevSize) inNext[it] else -1 }
        inPrev = IntArray(nextSize) { if (it < prevSize) inPrev[it] else -1 }
    }

    fun link(edge: Int, u: Int, v: Int): Boolean {
        if (u == v || member[edge]) return false
        member[edge] = true
        val oldOut = outHead[u]
        outNext[edge] = oldOut
        outPrev[edge] = -1
        if (oldOut >= 0) outPrev[oldOut] = edge
        outHead[u] = edge
        val oldIn = inHead[v]
        inNext[edge] = oldIn
        inPrev[edge] = -1
        if (oldIn >= 0) inPrev[oldIn] = edge
        inHead[v] = edge
        if (oldOut < 0 && inHead[u] >= 0) addCore(u)
        if (oldIn < 0 && outHead[v] >= 0) addCore(v)
        return true
    }

    fun unlink(edge: Int, u: Int, v: Int): Boolean {
        if (!member[edge]) return false
        member[edge] = false
        val prevOut = outPrev[edge]
        val nextOut = outNext[edge]
        if (prevOut >= 0) outNext[prevOut] = nextOut else outHead[u] = nextOut
        if (nextOut >= 0) outPrev[nextOut] = prevOut
        outPrev[edge] = -1
        outNext[edge] = -1
        val prevIn = inPrev[edge]
        val nextIn = inNext[edge]
        if (prevIn >= 0) inNext[prevIn] = nextIn else inHead[v] = nextIn
        if (nextIn >= 0) inPrev[nextIn] = prevIn
        inPrev[edge] = -1
        inNext[edge] = -1
        if (outHead[u] < 0) removeCore(u)
        if (inHead[v] < 0) removeCore(v)
        return true
    }

    // Sinks (no outgoing tight edges) lie below core nodes, and pure sources (no incoming tight edges)
    // lie above them. An edge `u -> v` that introduces no new core node preserves this reverse
    // topological order whenever it moves downward across tiers or within core completion order.
    fun preservesOrder(u: Int, v: Int, sccOrder: IntArray): Boolean {
        if (outHead[u] < 0 && inHead[u] >= 0) return false
        if (inHead[v] < 0 && outHead[v] >= 0) return false
        if (inHead[u] < 0 || outHead[v] < 0) return true
        return sccOrder[v] < sccOrder[u]
    }

    @Suppress("LongParameterList", "ReturnCount", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun updateAfterShift(
        settledNodes: IntArrayList,
        scratch: DifferencePathScratch,
        source: IntArray,
        target: IntArray,
        activeHead: IntArray,
        activeNext: IntArray,
        strict: BooleanArray,
        hasStrict: Boolean,
        lane: LongDifferenceLane,
        stop: ExecutionControl,
    ): Boolean {
        val accounting = stop.accounting
        var budget = stop.unmeteredSteps()
        var budgetStart = budget
        // Every tight edge entering settledNodes from outside becomes strictly slack because the
        // target potential decreased while the source potential did not.
        for (i in 0 until settledNodes.size) {
            val b = settledNodes[i]
            var e = inHead[b]
            while (e >= 0) {
                if (budget > 0) {
                    budget--
                } else {
                    if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                    if (stop()) return false
                    budget = stop.unmeteredSteps()
                    budgetStart = budget
                }
                accounting?.charge(1)
                val next = inNext[e]
                val a = source[e]
                if (!scratch.settled(a)) unlink(e, a, b)
                e = next
            }
        }
        val potential = lane.potential
        val weights = lane.weights
        val eps = lane.potentialEps
        for (i in 0 until settledNodes.size) {
            val a = settledNodes[i]
            val pa = potential[a]
            val ea = eps[a]
            var e = activeHead[a]
            while (e >= 0) {
                if (budget > 0) {
                    budget--
                } else {
                    if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                    if (stop()) return false
                    budget = stop.unmeteredSteps()
                    budgetStart = budget
                }
                accounting?.charge(1)
                val b = target[e]
                if (a != b) {
                    val w = weights[e]
                    val sum = pa + w
                    val tight = sum == potential[b] && !addOverflows(pa, w) &&
                        (!hasStrict || isEpsTight(strict[e], ea, eps[b]))
                    if (tight) link(e, a, b) else unlink(e, a, b)
                }
                e = activeNext[e]
            }
        }
        if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
        return true
    }

    fun denseRanks(sccOrder: IntArray): IntArray {
        val ranks = IntArray(numNodes)
        var next = 0
        for (node in 0 until numNodes) {
            if (outHead[node] < 0) ranks[node] = next++
        }
        val coreBase = next
        var coreSccs = 0
        for (i in 0 until coreCount) {
            val node = coreNodes[i]
            val order = sccOrder[node]
            ranks[node] = coreBase + order
            if (order + 1 > coreSccs) coreSccs = order + 1
        }
        next = coreBase + coreSccs
        for (node in 0 until numNodes) {
            if (outHead[node] >= 0 && inHead[node] < 0) ranks[node] = next++
        }
        return ranks
    }

    // Resumes iterative Tarjan over `coreNodes[0 until coreCount]`. Non-core nodes are singletons
    // whose `sccId[x] == x` and `sccStart[x] == -1`; multi-node SCCs store their Tarjan root as
    // `sccId` and record modified entries in `dirtySccNodes`/`dirtySccRoots` for O(dirty) resets.
    @Suppress("LongParameterList")
    fun resumeCoreStrongComponents(
        tarjan: StrongComponentScratch,
        target: IntArray,
        sccId: IntArray,
        sccOrder: IntArray,
        sccStart: IntArray,
        sccEnd: IntArray,
        sccNodes: IntArray,
        dirtySccNodes: IntArrayList,
        dirtySccRoots: IntArrayList,
        stop: ExecutionControl,
    ): Boolean {
        val total = coreCount
        if (tarjan.activeTotal < 0) {
            clearDirty(sccId, sccStart, dirtySccNodes, dirtySccRoots)
            if (total == 0) return true
            val index = tarjan.index
            for (i in 0 until total) index[coreNodes[i]] = -1
            tarjan.beginSparse(total)
        }
        return tarjan.resumeDifferenceComponents(
            total, outHead, outNext, stop,
            nodeAt = { coreNodes[it] },
            target = { _, edge ->
                val node = target[edge]
                if (outHead[node] >= 0) node else -1
            },
        ) { member, root, order, first ->
            sccOrder[member] = order
            if (!first || member != root) {
                if (first) sccStart[root] = tarjan.memberCount
                sccId[member] = root
                tarjan.appendMember(sccNodes, member)
                dirtySccNodes.add(member)
                if (member == root) {
                    sccEnd[root] = tarjan.memberCount
                    dirtySccRoots.add(root)
                }
            }
        }
    }

    private fun addCore(node: Int) {
        if (corePos[node] >= 0) return
        corePos[node] = coreCount
        coreNodes[coreCount++] = node
    }

    private fun removeCore(node: Int) {
        val pos = corePos[node]
        if (pos < 0) return
        val last = coreNodes[--coreCount]
        if (pos < coreCount) {
            coreNodes[pos] = last
            corePos[last] = pos
        }
        corePos[node] = -1
    }

    private fun clearDirty(
        sccId: IntArray,
        sccStart: IntArray,
        dirtySccNodes: IntArrayList,
        dirtySccRoots: IntArrayList,
    ) {
        for (i in 0 until dirtySccNodes.size) {
            val node = dirtySccNodes[i]
            sccId[node] = node
        }
        dirtySccNodes.clear()
        for (i in 0 until dirtySccRoots.size) {
            sccStart[dirtySccRoots[i]] = -1
        }
        dirtySccRoots.clear()
    }
}

@Suppress("LongParameterList")
internal inline fun StrongComponentScratch.resumeDifferenceComponents(
    total: Int,
    head: IntArray,
    nextEdge: IntArray,
    stop: ExecutionControl,
    nodeAt: (Int) -> Int = { it },
    target: (Int, Int) -> Int,
    pop: (member: Int, root: Int, order: Int, first: Boolean) -> Unit,
): Boolean {
    val accounting = stop.accounting
    var budget = stop.unmeteredSteps()
    var budgetStart = budget
    val count = walkStrongComponents(
        total, this,
        stop = poll@{
            if (budget > 0) {
                budget--
            } else {
                if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                if (stop()) return@poll true
                budget = stop.unmeteredSteps()
                budgetStart = budget
            }
            accounting?.charge(1)
            false
        },
        root = {},
        first = { head[it] },
        next = { _, edge -> nextEdge[edge] },
        target = target,
        nodeAt = nodeAt,
        pop = pop,
    )
    if (count < 0) return false
    if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
    return true
}

private fun isEpsTight(isStrict: Boolean, fromEps: Long, toEps: Long): Boolean =
    if (isStrict) fromEps != Long.MIN_VALUE && fromEps - 1L == toEps else fromEps == toEps
