package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.subExactOrNull

private val HALF = BigFraction.of(1L, 2L)

internal sealed interface RealPotentials {
    class Found(
        val values: Array<BigFraction>,
        val strictOffsets: LongArray,
    ) : RealPotentials

    data object Infeasible : RealPotentials

    data object Abandoned : RealPotentials
}

internal sealed interface RealActivationResult {
    data object Consistent : RealActivationResult

    class Conflict(val cycleEdges: IntArray) : RealActivationResult

    data object Abandoned : RealActivationResult
}

// Real difference constraints `to - from <= c` (eps = 0) and `to - from < c` (eps = -1) over
// infinitesimal weights `(c, eps)` representing `c + eps * delta` for arbitrarily small `delta > 0`.
internal class RealDifferenceGraph(val numVars: Int) {
    private val from = IntArrayList()
    private val to = IntArrayList()
    private val weight = ArrayList<BigFraction>()
    private val strictFlags = ArrayList<Boolean>()

    val size: Int get() = from.size

    fun addEdge(source: Int, target: Int, bound: BigFraction, strict: Boolean = false): Int {
        from.add(source)
        to.add(target)
        weight.add(bound)
        strictFlags.add(strict)
        return from.size - 1
    }

    @Suppress("ReturnCount")
    fun potentials(
        active: BooleanArray? = null,
        cancelled: () -> Boolean = { false },
        initial: RealPotentials.Found? = null,
        onNegativeCycle: ((IntArray) -> Unit)? = null,
        onWork: ((Long) -> Unit)? = null,
    ): RealPotentials {
        require(initial == null || (initial.values.size == numVars && initial.strictOffsets.size == numVars))
        onWork?.invoke(numVars.toLong() * 2L)
        val distVal = initial?.values?.copyOf() ?: Array(numVars) { BigFraction.ZERO }
        val distEps = initial?.strictOffsets?.copyOf() ?: LongArray(numVars)
        val predecessor = IntArray(numVars) { -1 }
        var untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
        repeat(numVars) {
            onWork?.invoke(size.toLong())
            if (cancelled()) return RealPotentials.Abandoned
            var changed = false
            for (e in 0 until size) {
                if (--untilPoll <= 0) {
                    untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                    if (cancelled()) return RealPotentials.Abandoned
                }
                if (active != null && !active[e]) continue
                val u = from[e]
                val v = to[e]
                val edgeEps = if (strictFlags[e]) -1L else 0L
                val relaxedEps = addExactOrNull(distEps[u], edgeEps) ?: return RealPotentials.Abandoned
                val edgeWeight = weight[e]
                onWork?.invoke(exactWorkUnits(distVal[u], edgeWeight))
                val relaxedVal = distVal[u] + edgeWeight
                if (compareInfExact(relaxedVal, relaxedEps, distVal[v], distEps[v]) < 0) {
                    distVal[v] = relaxedVal
                    distEps[v] = relaxedEps
                    predecessor[v] = e
                    changed = true
                }
            }
            if (!changed) return RealPotentials.Found(distVal, distEps)
            val negative = hasNegativePredecessorCycle(predecessor, cancelled, onNegativeCycle, onWork)
                ?: return RealPotentials.Abandoned
            if (cancelled()) return RealPotentials.Abandoned
            if (negative) return RealPotentials.Infeasible
        }
        return RealPotentials.Infeasible
    }

    @Suppress("ReturnCount")
    fun extractWitness(
        potentials: RealPotentials.Found,
        active: BooleanArray? = null,
        zeroNode: Int = -1,
        stop: ExecutionControl = ExecutionControl.Never,
    ): Array<BigFraction>? {
        val values = potentials.values
        val offsets = potentials.strictOffsets
        require(values.size == numVars && offsets.size == numVars)
        val baseVal = if (zeroNode in 0 until numVars) values[zeroNode] else BigFraction.ZERO
        val baseEps = if (zeroNode in 0 until numVars) offsets[zeroNode] else 0L
        var anyStrictOffset = false
        for (i in 0 until numVars) {
            stop.charge(1)
            if (stop()) return null
            if (offsets[i] != baseEps) {
                anyStrictOffset = true
                break
            }
        }
        if (!anyStrictOffset) {
            return Array(numVars) { i ->
                stop.charge(exactWorkUnits(values[i], baseVal))
                if (stop()) return null
                values[i] - baseVal
            }
        }
        var minRatio: BigFraction? = null
        for (e in 0 until size) {
            stop.charge(1)
            if (stop()) return null
            if (active != null && !active[e]) continue
            val u = from[e]
            val v = to[e]
            val deltaEps = bigIntOf(offsets[v]) - bigIntOf(offsets[u])
            if (deltaEps.signum() <= 0) continue
            val w = weight[e]
            stop.charge(exactWorkUnits(values[v], values[u]) + exactWorkUnits(w, values[v]))
            val slack = w - (values[v] - values[u])
            if (slack.signum() <= 0) return null
            val ratio = slack * BigFraction.of(BIG_ONE, deltaEps)
            if (minRatio == null || ratio < minRatio) minRatio = ratio
        }
        val delta = chooseDelta(minRatio)
        return Array(numVars) { i ->
            val pDiff = values[i] - baseVal
            val kDiff = bigIntOf(offsets[i]) - bigIntOf(baseEps)
            stop.charge(exactWorkUnits(pDiff, delta))
            if (stop()) return null
            if (kDiff.signum() == 0) pDiff else pDiff + BigFraction.of(kDiff, BIG_ONE) * delta
        }
    }

    @Suppress("ReturnCount")
    private fun hasNegativePredecessorCycle(
        predecessor: IntArray,
        cancelled: () -> Boolean,
        onNegativeCycle: ((IntArray) -> Unit)?,
        onWork: ((Long) -> Unit)?,
    ): Boolean? {
        onWork?.invoke(numVars.toLong() * 6L)
        if (cancelled()) return null
        val visited = IntArray(numVars) { -1 }
        var untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
        for (start in 0 until numVars) {
            if (--untilPoll <= 0) {
                untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                if (cancelled()) return null
            }
            var vertex = start
            while (visited[vertex] == -1 && predecessor[vertex] >= 0) {
                if (--untilPoll <= 0) {
                    untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                    if (cancelled()) return null
                }
                visited[vertex] = start
                vertex = from[predecessor[vertex]]
            }
            if (visited[vertex] != start) continue
            val cycleStart = vertex
            var sumVal = BigFraction.ZERO
            var sumEps = 0L
            var overflow = false
            do {
                if (--untilPoll <= 0) {
                    untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                    if (cancelled()) return null
                }
                val edge = predecessor[vertex]
                val edgeEps = if (strictFlags[edge]) -1L else 0L
                val nextEps = addExactOrNull(sumEps, edgeEps)
                if (nextEps == null) overflow = true else sumEps = nextEps
                val w = weight[edge]
                onWork?.invoke(exactWorkUnits(sumVal, w))
                sumVal += w
                vertex = from[edge]
            } while (vertex != cycleStart)
            if (!overflow && isNegativeInfExact(sumVal, sumEps)) {
                if (onNegativeCycle != null) {
                    val edges = IntArrayList()
                    do {
                        if (--untilPoll <= 0) {
                            untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                            if (cancelled()) return null
                        }
                        val edge = predecessor[vertex]
                        edges.add(edge)
                        vertex = from[edge]
                    } while (vertex != cycleStart)
                    if (cancelled()) return null
                    onNegativeCycle(edges.toIntArray())
                }
                return true
            }
        }
        return false
    }
}

// Incremental real-difference potential engine using Cotton and Maler's reduced-weight Dijkstra
// (SAT 2006, https://doi.org/10.1007/11814948_19). Operates in scaled 64-bit integer space when a
// common denominator fits safely, promoting seamlessly to arbitrary-precision BigFraction on overflow.
@Suppress("TooManyFunctions")
internal class RealDifferenceEngine private constructor(
    val numNodes: Int,
    val source: IntArray,
    val target: IntArray,
    val strict: BooleanArray,
    val exactWeights: Array<BigFraction>,
    private val scaleDen: Long,
    private val longWeights: LongArray?,
) {
    private var useLong: Boolean = longWeights != null
    private val potVal: LongArray = if (useLong) LongArray(numNodes) else LongArray(0)
    private val potEps: LongArray = LongArray(numNodes)
    private var exactPotVal: Array<BigFraction> =
        if (useLong) emptyArray() else Array(numNodes) { BigFraction.ZERO }

    private val active = BooleanArray(source.size)
    private val activeHead = IntArray(numNodes) { -1 }
    private val activeNext = IntArray(source.size) { -1 }
    private val activePrev = IntArray(source.size) { -1 }
    private val activeTrail = IntArrayList()
    private val activeLevels = IntArrayList()

    private val scratch = RealDifferencePathScratch(numNodes)
    private val settledNodes = IntArrayList()
    private val bucketNeeded = IntArrayList()
    private val bfsQueue = IntArray(numNodes)
    private val bfsVisited = IntArray(numNodes)
    private val bfsPred = IntArray(numNodes)
    private var bfsStamp = 0
    private var sccValid = false
    private var sccId: IntArray = EMPTY_INT_ARRAY
    private var tarjanIndex: IntArray = EMPTY_INT_ARRAY
    private var tarjanLow: IntArray = EMPTY_INT_ARRAY
    private var tarjanOnStack: BooleanArray = EMPTY_BOOLEAN_ARRAY
    private var tarjanStack: IntArray = EMPTY_INT_ARRAY
    private var dfsNode: IntArray = EMPTY_INT_ARRAY
    private var dfsEdge: IntArray = EMPTY_INT_ARRAY

    val edgeCount: Int get() = source.size

    fun isActive(edge: Int): Boolean = active[edge]

    fun retractTo(level: Int) {
        while (!activeTrail.isEmpty() && activeLevels.last() > level) {
            val edge = activeTrail.last()
            activeTrail.truncateTo(activeTrail.size - 1)
            activeLevels.truncateTo(activeLevels.size - 1)
            unlinkActive(edge)
        }
    }

    fun activateEdge(edge: Int, level: Int, stop: ExecutionControl): RealActivationResult {
        if (active[edge]) return RealActivationResult.Consistent
        val u = source[edge]
        val v = target[edge]
        val edgeEps = if (strict[edge]) -1L else 0L
        if (u == v) {
            val negative = if (useLong) {
                isNegativeInfLong(checkNotNull(longWeights)[edge], edgeEps)
            } else {
                isNegativeInfExact(exactWeights[edge], edgeEps)
            }
            if (negative) return RealActivationResult.Conflict(intArrayOf(edge))
            linkActive(edge, level)
            return RealActivationResult.Consistent
        }
        return if (useLong) {
            activateEdgeLong(edge, u, v, edgeEps, level, stop)
        } else {
            activateEdgeExact(edge, u, v, edgeEps, level, stop)
        }
    }

    @Suppress("ReturnCount")
    private fun activateEdgeLong(
        edge: Int,
        u: Int,
        v: Int,
        edgeEps: Long,
        level: Int,
        stop: ExecutionControl,
    ): RealActivationResult {
        val weights = checkNotNull(longWeights)
        val w = weights[edge]
        var gammaVal = computeLongReduced(potVal[u], w, potVal[v])
        var gammaEps = computeLongReduced(potEps[u], edgeEps, potEps[v])
        if (gammaVal == null || gammaEps == null) {
            if (!recenterLongPotentials()) {
                promoteToExact()
                return activateEdgeExact(edge, u, v, edgeEps, level, stop)
            }
            gammaVal = computeLongReduced(potVal[u], w, potVal[v])
            gammaEps = computeLongReduced(potEps[u], edgeEps, potEps[v])
            if (gammaVal == null || gammaEps == null) {
                promoteToExact()
                return activateEdgeExact(edge, u, v, edgeEps, level, stop)
            }
        }
        if (!isNegativeInfLong(gammaVal, gammaEps)) {
            linkActive(edge, level)
            return RealActivationResult.Consistent
        }
        val limitVal = subExactOrNull(0L, gammaVal)
        val limitEps = subExactOrNull(0L, gammaEps)
        if (limitVal == null || limitEps == null) {
            promoteToExact()
            return activateEdgeExact(edge, u, v, edgeEps, level, stop)
        }
        var status = runIncrementalLongDijkstra(edge, u, v, gammaVal, gammaEps, limitVal, limitEps, stop)
        if (status === LongIncrementalOutcome.Overflow && recenterLongPotentials()) {
            status = runIncrementalLongDijkstra(edge, u, v, gammaVal, gammaEps, limitVal, limitEps, stop)
        }
        return when (status) {
            is LongIncrementalOutcome.Conflict -> RealActivationResult.Conflict(status.cycle)
            LongIncrementalOutcome.Abandoned -> RealActivationResult.Abandoned
            LongIncrementalOutcome.Overflow -> {
                promoteToExact()
                activateEdgeExact(edge, u, v, edgeEps, level, stop)
            }
            LongIncrementalOutcome.Updated -> {
                linkActive(edge, level)
                RealActivationResult.Consistent
            }
        }
    }

    private sealed interface LongIncrementalOutcome {
        data object Updated : LongIncrementalOutcome
        class Conflict(val cycle: IntArray) : LongIncrementalOutcome
        data object Abandoned : LongIncrementalOutcome
        data object Overflow : LongIncrementalOutcome
    }

    @Suppress("ReturnCount", "LongParameterList")
    private fun runIncrementalLongDijkstra(
        newEdge: Int,
        u: Int,
        v: Int,
        gammaVal: Long,
        gammaEps: Long,
        limitVal: Long,
        limitEps: Long,
        stop: ExecutionControl,
    ): LongIncrementalOutcome {
        val weights = checkNotNull(longWeights)
        val accounting = stop.accounting
        scratch.begin(v, EMPTY_ENDPOINTS, exact = false, stop)
        settledNodes.clear()
        while (!scratch.longHeap.isEmpty()) {
            if (stop()) return LongIncrementalOutcome.Abandoned
            accounting?.charge(1)
            val x = scratch.longHeap.pop(stop)
            scratch.settle(x)
            settledNodes.add(x)
            if (x == u) {
                scratch.completion = DifferencePathCompletion.Completed
                val path = scratch.pathTo(u, source, stop) ?: return LongIncrementalOutcome.Abandoned
                val cycle = IntArray(path.size + 1) { if (it < path.size) path[it] else newEdge }
                return LongIncrementalOutcome.Conflict(cycle)
            }
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return LongIncrementalOutcome.Abandoned
                val y = target[e]
                if (!scratch.settled(y)) {
                    val eEps = if (strict[e]) -1L else 0L
                    val redVal = computeLongReduced(potVal[x], weights[e], potVal[y])
                        ?: return LongIncrementalOutcome.Overflow
                    val redEps = computeLongReduced(potEps[x], eEps, potEps[y])
                        ?: return LongIncrementalOutcome.Overflow
                    if (isNegativeInfLong(redVal, redEps)) return LongIncrementalOutcome.Overflow
                    val candVal = addExactOrNull(scratch.longDistVal[x], redVal)
                        ?: return LongIncrementalOutcome.Overflow
                    val candEps = addExactOrNull(scratch.longDistEps[x], redEps)
                        ?: return LongIncrementalOutcome.Overflow
                    if (compareInfLong(candVal, candEps, limitVal, limitEps) < 0 &&
                        (!scratch.reached(y) ||
                            compareInfLong(candVal, candEps, scratch.longDistVal[y], scratch.longDistEps[y]) < 0)
                    ) {
                        scratch.reach(y)
                        scratch.longDistVal[y] = candVal
                        scratch.longDistEps[y] = candEps
                        scratch.predecessor[y] = e
                        scratch.longHeap.push(y, candVal, candEps, stop)
                    }
                }
                e = activeNext[e]
            }
        }
        // Pre-validate every potential update before mutating so overflow leaves potentials intact.
        for (i in 0 until settledNodes.size) {
            val x = settledNodes[i]
            val deltaVal = addExactOrNull(scratch.longDistVal[x], gammaVal) ?: return LongIncrementalOutcome.Overflow
            val deltaEps = addExactOrNull(scratch.longDistEps[x], gammaEps) ?: return LongIncrementalOutcome.Overflow
            addExactOrNull(potVal[x], deltaVal) ?: return LongIncrementalOutcome.Overflow
            addExactOrNull(potEps[x], deltaEps) ?: return LongIncrementalOutcome.Overflow
        }
        for (i in 0 until settledNodes.size) {
            val x = settledNodes[i]
            potVal[x] += scratch.longDistVal[x] + gammaVal
            potEps[x] += scratch.longDistEps[x] + gammaEps
        }
        return LongIncrementalOutcome.Updated
    }

    @Suppress("ReturnCount")
    private fun activateEdgeExact(
        edge: Int,
        u: Int,
        v: Int,
        edgeEps: Long,
        level: Int,
        stop: ExecutionControl,
    ): RealActivationResult {
        val accounting = stop.accounting
        val w = exactWeights[edge]
        accounting?.charge(exactWorkUnits(exactPotVal[u], w) + exactWorkUnits(w, exactPotVal[v]))
        val gammaVal = exactPotVal[u] + w - exactPotVal[v]
        val gammaEps = computeLongReduced(potEps[u], edgeEps, potEps[v]) ?: run {
            if (!recenterExactEps()) return RealActivationResult.Abandoned
            computeLongReduced(potEps[u], edgeEps, potEps[v]) ?: return RealActivationResult.Abandoned
        }
        if (!isNegativeInfExact(gammaVal, gammaEps)) {
            linkActive(edge, level)
            return RealActivationResult.Consistent
        }
        val limitVal = gammaVal.negated()
        val limitEps = subExactOrNull(0L, gammaEps) ?: return RealActivationResult.Abandoned
        scratch.begin(v, EMPTY_ENDPOINTS, exact = true, stop)
        settledNodes.clear()
        while (!scratch.exactHeap.isEmpty()) {
            if (stop()) return RealActivationResult.Abandoned
            accounting?.charge(1)
            val x = scratch.exactHeap.pop(stop)
            scratch.settle(x)
            settledNodes.add(x)
            if (x == u) {
                scratch.completion = DifferencePathCompletion.Completed
                val path = scratch.pathTo(u, source, stop) ?: return RealActivationResult.Abandoned
                val cycle = IntArray(path.size + 1) { if (it < path.size) path[it] else edge }
                return RealActivationResult.Conflict(cycle)
            }
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return RealActivationResult.Abandoned
                val y = target[e]
                if (!scratch.settled(y)) {
                    val eEps = if (strict[e]) -1L else 0L
                    val redEps = computeLongReduced(potEps[x], eEps, potEps[y])
                        ?: return RealActivationResult.Abandoned
                    val ew = exactWeights[e]
                    accounting?.charge(exactWorkUnits(exactPotVal[x], ew) + exactWorkUnits(ew, exactPotVal[y]))
                    val redVal = exactPotVal[x] + ew - exactPotVal[y]
                    if (isNegativeInfExact(redVal, redEps)) return RealActivationResult.Abandoned
                    val candEps = addExactOrNull(scratch.exactDistEps[x], redEps)
                        ?: return RealActivationResult.Abandoned
                    accounting?.charge(exactWorkUnits(scratch.exactDistVal[x], redVal))
                    val candVal = scratch.exactDistVal[x] + redVal
                    if (compareInfExact(candVal, candEps, limitVal, limitEps) < 0 &&
                        (!scratch.reached(y) ||
                            compareInfExact(candVal, candEps, scratch.exactDistVal[y], scratch.exactDistEps[y]) < 0)
                    ) {
                        scratch.reach(y)
                        scratch.exactDistVal[y] = candVal
                        scratch.exactDistEps[y] = candEps
                        scratch.predecessor[y] = e
                        scratch.exactHeap.push(y, candVal, candEps, stop)
                    }
                }
                e = activeNext[e]
            }
        }
        for (i in 0 until settledNodes.size) {
            val x = settledNodes[i]
            val deltaEps = addExactOrNull(scratch.exactDistEps[x], gammaEps) ?: return RealActivationResult.Abandoned
            addExactOrNull(potEps[x], deltaEps) ?: return RealActivationResult.Abandoned
        }
        for (i in 0 until settledNodes.size) {
            val x = settledNodes[i]
            accounting?.charge(exactWorkUnits(exactPotVal[x], scratch.exactDistVal[x]))
            exactPotVal[x] = exactPotVal[x] + scratch.exactDistVal[x] + gammaVal
            potEps[x] += scratch.exactDistEps[x] + gammaEps
        }
        linkActive(edge, level)
        return RealActivationResult.Consistent
    }

    // Checks whether the current feasible potential satisfies `x[t] - x[s] == bound` exactly in
    // `(value, eps)` space. Only when it does can active edges possibly force the equality.
    fun potentialEquals(s: Int, t: Int, exactBound: BigFraction, scaledBound: Long?): Boolean {
        if (potEps[t] != potEps[s]) return false
        return if (useLong && scaledBound != null) {
            val diff = subExactOrNull(potVal[t], potVal[s])
            if (diff != null) diff == scaledBound
            else BigFraction.of(bigIntOf(potVal[t]) - bigIntOf(potVal[s]), bigIntOf(scaleDen)) == exactBound
        } else if (useLong) {
            BigFraction.of(bigIntOf(potVal[t]) - bigIntOf(potVal[s]), bigIntOf(scaleDen)) == exactBound
        } else {
            exactPotVal[t] - exactPotVal[s] == exactBound
        }
    }

    // BFS over active edges with zero reduced weight `(0, 0)`. Under a feasible potential every active
    // edge has non-negative reduced weight, so a zero-reduced-weight path from `from` to `to` exists
    // iff `x[to] - x[from] <= p[to] - p[from]` is entailed by the active edges.
    @Suppress("ReturnCount")
    fun zeroReducedPath(from: Int, to: Int, stop: ExecutionControl): IntArray? {
        if (from == to) return IntArray(0)
        val accounting = stop.accounting
        if (bfsStamp == Int.MAX_VALUE) {
            accounting?.charge(bfsVisited.size.toLong())
            bfsVisited.fill(0)
            bfsStamp = 0
        }
        val mark = ++bfsStamp
        var head = 0
        var tail = 0
        bfsVisited[from] = mark
        bfsPred[from] = -1
        bfsQueue[tail++] = from
        val weights = longWeights
        while (head < tail) {
            if (stop()) return null
            val x = bfsQueue[head++]
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return null
                val y = target[e]
                if (bfsVisited[y] != mark && isZeroReducedEdge(e, x, y, weights, accounting)) {
                    bfsVisited[y] = mark
                    bfsPred[y] = e
                    if (y == to) return extractBfsPath(from, to, stop)
                    bfsQueue[tail++] = y
                }
                e = activeNext[e]
            }
        }
        return null
    }

    private fun isZeroReducedEdge(
        e: Int,
        x: Int,
        y: Int,
        weights: LongArray?,
        accounting: com.eignex.klause.util.WorkMeter?,
    ): Boolean {
        val eEps = if (strict[e]) -1L else 0L
        val redEps = computeLongReduced(potEps[x], eEps, potEps[y]) ?: return false
        if (redEps != 0L) return false
        return if (useLong && weights != null) {
            computeLongReduced(potVal[x], weights[e], potVal[y]) == 0L
        } else {
            val ew = exactWeights[e]
            accounting?.charge(exactWorkUnits(exactPotVal[x], ew) + exactWorkUnits(ew, exactPotVal[y]))
            (exactPotVal[x] + ew - exactPotVal[y]).isZero
        }
    }

    @Suppress("ReturnCount")
    private fun extractBfsPath(from: Int, to: Int, stop: ExecutionControl): IntArray? {
        val path = IntArrayList()
        var current = to
        while (current != from) {
            stop.charge(1)
            if (stop() || path.size >= numNodes) return null
            val edge = bfsPred[current]
            if (edge !in source.indices) return null
            path.add(edge)
            current = source[edge]
        }
        return path.toIntArray()
    }

    private fun ensureTarjanScratch() {
        if (sccId.size == numNodes) return
        sccId = IntArray(numNodes)
        tarjanIndex = IntArray(numNodes)
        tarjanLow = IntArray(numNodes)
        tarjanOnStack = BooleanArray(numNodes)
        tarjanStack = IntArray(numNodes)
        dfsNode = IntArray(numNodes)
        dfsEdge = IntArray(numNodes)
    }

    // Computes strongly connected components of the zero-reduced-weight active subgraph `G_0` via
    // iterative Tarjan's algorithm. Under feasible potentials, both zero-reduced paths `s -> t` and
    // `t -> s` exist iff `s` and `t` belong to the same SCC of `G_0`.
    @Suppress("ReturnCount")
    fun ensureZeroReducedScc(stop: ExecutionControl): Boolean {
        if (sccValid) return true
        ensureTarjanScratch()
        val accounting = stop.accounting
        tarjanIndex.fill(-1)
        var nextIndex = 0
        var nextScc = 0
        var stackTop = 0
        val weights = longWeights
        fun abort(): Boolean {
            while (stackTop > 0) tarjanOnStack[tarjanStack[--stackTop]] = false
            return false
        }
        for (start in 0 until numNodes) {
            if (tarjanIndex[start] >= 0) continue
            accounting?.charge(1)
            if (stop()) return abort()
            if (activeHead[start] < 0) {
                tarjanIndex[start] = nextIndex++
                sccId[start] = nextScc++
                continue
            }
            var dfsTop = 0
            tarjanIndex[start] = nextIndex
            tarjanLow[start] = nextIndex
            nextIndex++
            tarjanStack[stackTop++] = start
            tarjanOnStack[start] = true
            dfsNode[dfsTop] = start
            dfsEdge[dfsTop] = activeHead[start]
            dfsTop++
            while (dfsTop > 0) {
                val v = dfsNode[dfsTop - 1]
                val e = dfsEdge[dfsTop - 1]
                if (e >= 0) {
                    dfsEdge[dfsTop - 1] = activeNext[e]
                    accounting?.charge(1)
                    if (stop()) return abort()
                    val w = target[e]
                    if (!isZeroReducedEdge(e, v, w, weights, accounting)) continue
                    if (tarjanIndex[w] < 0) {
                        tarjanIndex[w] = nextIndex
                        tarjanLow[w] = nextIndex
                        nextIndex++
                        tarjanStack[stackTop++] = w
                        tarjanOnStack[w] = true
                        dfsNode[dfsTop] = w
                        dfsEdge[dfsTop] = activeHead[w]
                        dfsTop++
                    } else if (tarjanOnStack[w] && tarjanIndex[w] < tarjanLow[v]) {
                        tarjanLow[v] = tarjanIndex[w]
                    }
                } else {
                    dfsTop--
                    if (tarjanLow[v] == tarjanIndex[v]) {
                        val id = nextScc++
                        while (true) {
                            val member = tarjanStack[--stackTop]
                            tarjanOnStack[member] = false
                            sccId[member] = id
                            if (member == v) break
                        }
                    }
                    if (dfsTop > 0) {
                        val parent = dfsNode[dfsTop - 1]
                        if (tarjanLow[v] < tarjanLow[parent]) tarjanLow[parent] = tarjanLow[v]
                    }
                }
            }
        }
        sccValid = true
        return true
    }

    fun sameZeroReducedScc(s: Int, t: Int): Boolean = s == t || (sccValid && sccId[s] == sccId[t])

    // Filters open edges into `origin` to those violated by the current feasible potential
    // (`gamma(e) < (0, 0)`), then runs bounded reduced-weight Dijkstra pruned at `max(-gamma(e))`.
    // Edges already satisfied by the current potential cannot close a negative cycle.
    @Suppress("ReturnCount")
    fun shortestPathsForOpenBucket(
        origin: Int,
        openEdges: IntArrayList,
        violatedEdges: IntArrayList,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        violatedEdges.clear()
        bucketNeeded.clear()
        return if (useLong) {
            shortestPathsForOpenBucketLong(origin, openEdges, violatedEdges, queryScratch, stop)
        } else {
            shortestPathsForOpenBucketExact(origin, openEdges, violatedEdges, queryScratch, stop)
        }
    }

    @Suppress("ReturnCount")
    private fun shortestPathsForOpenBucketLong(
        origin: Int,
        openEdges: IntArrayList,
        violatedEdges: IntArrayList,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        val weights = checkNotNull(longWeights)
        val accounting = stop.accounting
        val originVal = potVal[origin]
        val originEps = potEps[origin]
        var maxLimitVal = 0L
        var maxLimitEps = 0L
        var unbounded = false
        for (i in 0 until openEdges.size) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned
            val edge = openEdges[i]
            val u = source[edge]
            val edgeEps = if (strict[edge]) -1L else 0L
            val gammaVal = computeLongReduced(potVal[u], weights[edge], originVal)
            val gammaEps = computeLongReduced(potEps[u], edgeEps, originEps)
            if (gammaVal == null || gammaEps == null) {
                unbounded = true
                violatedEdges.add(edge)
                bucketNeeded.add(u)
            } else if (isNegativeInfLong(gammaVal, gammaEps)) {
                violatedEdges.add(edge)
                bucketNeeded.add(u)
                if (!unbounded) {
                    val limVal = subExactOrNull(0L, gammaVal)
                    val limEps = subExactOrNull(0L, gammaEps)
                    if (limVal == null || limEps == null) {
                        unbounded = true
                    } else if (compareInfLong(limVal, limEps, maxLimitVal, maxLimitEps) > 0) {
                        maxLimitVal = limVal
                        maxLimitEps = limEps
                    }
                }
            }
        }
        if (violatedEdges.isEmpty()) return DifferencePathCompletion.Declined
        return shortestPathsLong(origin, bucketNeeded, unbounded, maxLimitVal, maxLimitEps, queryScratch, stop)
    }

    @Suppress("ReturnCount")
    private fun shortestPathsForOpenBucketExact(
        origin: Int,
        openEdges: IntArrayList,
        violatedEdges: IntArrayList,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        val accounting = stop.accounting
        val originVal = exactPotVal[origin]
        val originEps = potEps[origin]
        var maxLimitVal = BigFraction.ZERO
        var maxLimitEps = 0L
        var unbounded = false
        for (i in 0 until openEdges.size) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned
            val edge = openEdges[i]
            val u = source[edge]
            val edgeEps = if (strict[edge]) -1L else 0L
            val w = exactWeights[edge]
            accounting?.charge(exactWorkUnits(exactPotVal[u], w) + exactWorkUnits(w, originVal))
            val gammaVal = exactPotVal[u] + w - originVal
            val gammaEps = computeLongReduced(potEps[u], edgeEps, originEps)
            if (gammaEps == null) {
                unbounded = true
                violatedEdges.add(edge)
                bucketNeeded.add(u)
            } else if (isNegativeInfExact(gammaVal, gammaEps)) {
                violatedEdges.add(edge)
                bucketNeeded.add(u)
                if (!unbounded) {
                    val limVal = gammaVal.negated()
                    val limEps = subExactOrNull(0L, gammaEps)
                    if (limEps == null) {
                        unbounded = true
                    } else if (compareInfExact(limVal, limEps, maxLimitVal, maxLimitEps) > 0) {
                        maxLimitVal = limVal
                        maxLimitEps = limEps
                    }
                }
            }
        }
        if (violatedEdges.isEmpty()) return DifferencePathCompletion.Declined
        return shortestPathsExact(origin, bucketNeeded, unbounded, maxLimitVal, maxLimitEps, queryScratch, stop)
    }

    @Suppress("ReturnCount", "LongParameterList")
    private fun shortestPathsLong(
        origin: Int,
        needed: IntIndexedCollection,
        unbounded: Boolean,
        maxLimitVal: Long,
        maxLimitEps: Long,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        val weights = checkNotNull(longWeights)
        val accounting = stop.accounting
        var pending = queryScratch.begin(origin, needed, exact = false, stop)
        while (!queryScratch.longHeap.isEmpty() && pending > 0) {
            if (stop()) return DifferencePathCompletion.Abandoned.also { queryScratch.completion = it }
            accounting?.charge(1)
            val x = queryScratch.longHeap.pop(stop)
            if (queryScratch.settle(x)) pending--
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return DifferencePathCompletion.Abandoned.also { queryScratch.completion = it }
                val y = target[e]
                if (!queryScratch.settled(y)) {
                    val eEps = if (strict[e]) -1L else 0L
                    val redVal = computeLongReduced(potVal[x], weights[e], potVal[y])
                        ?: return DifferencePathCompletion.Declined
                    val redEps = computeLongReduced(potEps[x], eEps, potEps[y])
                        ?: return DifferencePathCompletion.Declined
                    if (isNegativeInfLong(redVal, redEps)) return DifferencePathCompletion.Declined
                    val candVal = addExactOrNull(queryScratch.longDistVal[x], redVal)
                        ?: return DifferencePathCompletion.Declined
                    val candEps = addExactOrNull(queryScratch.longDistEps[x], redEps)
                        ?: return DifferencePathCompletion.Declined
                    val withinLimit = unbounded || compareInfLong(candVal, candEps, maxLimitVal, maxLimitEps) < 0
                    val improves = withinLimit && (!queryScratch.reached(y) || compareInfLong(
                        candVal, candEps, queryScratch.longDistVal[y], queryScratch.longDistEps[y],
                    ) < 0)
                    if (improves) {
                        queryScratch.reach(y)
                        queryScratch.longDistVal[y] = candVal
                        queryScratch.longDistEps[y] = candEps
                        queryScratch.predecessor[y] = e
                        queryScratch.longHeap.push(y, candVal, candEps, stop)
                    }
                }
                e = activeNext[e]
            }
        }
        val result = if (stop()) DifferencePathCompletion.Abandoned else DifferencePathCompletion.Completed
        queryScratch.completion = result
        return result
    }

    @Suppress("ReturnCount", "LongParameterList")
    private fun shortestPathsExact(
        origin: Int,
        needed: IntIndexedCollection,
        unbounded: Boolean,
        maxLimitVal: BigFraction,
        maxLimitEps: Long,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        val accounting = stop.accounting
        var pending = queryScratch.begin(origin, needed, exact = true, stop)
        while (!queryScratch.exactHeap.isEmpty() && pending > 0) {
            if (stop()) return DifferencePathCompletion.Abandoned.also { queryScratch.completion = it }
            accounting?.charge(1)
            val x = queryScratch.exactHeap.pop(stop)
            if (queryScratch.settle(x)) pending--
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return DifferencePathCompletion.Abandoned.also { queryScratch.completion = it }
                val y = target[e]
                if (!queryScratch.settled(y)) {
                    val eEps = if (strict[e]) -1L else 0L
                    val redEps = computeLongReduced(potEps[x], eEps, potEps[y])
                        ?: return DifferencePathCompletion.Declined
                    val ew = exactWeights[e]
                    accounting?.charge(exactWorkUnits(exactPotVal[x], ew) + exactWorkUnits(ew, exactPotVal[y]))
                    val redVal = exactPotVal[x] + ew - exactPotVal[y]
                    if (isNegativeInfExact(redVal, redEps)) return DifferencePathCompletion.Declined
                    val candEps = addExactOrNull(queryScratch.exactDistEps[x], redEps)
                        ?: return DifferencePathCompletion.Declined
                    accounting?.charge(exactWorkUnits(queryScratch.exactDistVal[x], redVal))
                    val candVal = queryScratch.exactDistVal[x] + redVal
                    val withinLimit = unbounded || compareInfExact(candVal, candEps, maxLimitVal, maxLimitEps) < 0
                    val improves = withinLimit && (!queryScratch.reached(y) || compareInfExact(
                        candVal, candEps, queryScratch.exactDistVal[y], queryScratch.exactDistEps[y],
                    ) < 0)
                    if (improves) {
                        queryScratch.reach(y)
                        queryScratch.exactDistVal[y] = candVal
                        queryScratch.exactDistEps[y] = candEps
                        queryScratch.predecessor[y] = e
                        queryScratch.exactHeap.push(y, candVal, candEps, stop)
                    }
                }
                e = activeNext[e]
            }
        }
        val result = if (stop()) DifferencePathCompletion.Abandoned else DifferencePathCompletion.Completed
        queryScratch.completion = result
        return result
    }

    @Suppress("ReturnCount")
    fun closesNegativeCycle(
        origin: Int,
        edge: Int,
        queryScratch: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): Boolean {
        val node = source[edge]
        val edgeEps = if (strict[edge]) -1L else 0L
        if (!queryScratch.exactMode && useLong) {
            val weights = checkNotNull(longWeights)
            val gammaVal = computeLongReduced(potVal[node], weights[edge], potVal[origin])
            val gammaEps = computeLongReduced(potEps[node], edgeEps, potEps[origin])
            if (gammaVal != null && gammaEps != null) {
                val cycleVal = addExactOrNull(queryScratch.longDistVal[node], gammaVal)
                val cycleEps = addExactOrNull(queryScratch.longDistEps[node], gammaEps)
                if (cycleVal != null && cycleEps != null) {
                    return isNegativeInfLong(cycleVal, cycleEps)
                }
            }
        }
        val originPot = if (useLong) BigFraction.of(potVal[origin], scaleDen) else exactPotVal[origin]
        val nodePot = if (useLong) BigFraction.of(potVal[node], scaleDen) else exactPotVal[node]
        val distVal = if (queryScratch.exactMode) {
            queryScratch.exactDistVal[node] - originPot + nodePot
        } else {
            BigFraction.of(queryScratch.longDistVal[node], scaleDen) - originPot + nodePot
        }
        val distEps = if (queryScratch.exactMode) {
            val off = subExactOrNull(queryScratch.exactDistEps[node], potEps[origin]) ?: return false
            addExactOrNull(off, potEps[node]) ?: return false
        } else {
            val off = subExactOrNull(queryScratch.longDistEps[node], potEps[origin]) ?: return false
            addExactOrNull(off, potEps[node]) ?: return false
        }
        val cycleEps = addExactOrNull(distEps, edgeEps) ?: return false
        stop.charge(exactWorkUnits(distVal, exactWeights[edge]))
        return isNegativeInfExact(distVal + exactWeights[edge], cycleEps)
    }

    @Suppress("ReturnCount")
    fun verifyNegativeCycle(edge: Int, path: IntArray, stop: ExecutionControl): Boolean {
        var current = source[edge]
        var sumEps = 0L
        if (useLong) {
            val weights = checkNotNull(longWeights)
            var sumVal = 0L
            for (step in path) {
                stop.charge(1)
                if (stop() || step !in source.indices || !active[step] || target[step] != current) return false
                sumVal = addExactOrNull(sumVal, weights[step]) ?: return verifyNegativeCycleExact(edge, path, stop)
                sumEps = addExactOrNull(sumEps, if (strict[step]) -1L else 0L) ?: return false
                current = source[step]
            }
            if (current != target[edge]) return false
            val cycleVal = addExactOrNull(sumVal, weights[edge]) ?: return verifyNegativeCycleExact(edge, path, stop)
            val cycleEps = addExactOrNull(sumEps, if (strict[edge]) -1L else 0L) ?: return false
            return isNegativeInfLong(cycleVal, cycleEps)
        }
        return verifyNegativeCycleExact(edge, path, stop)
    }

    @Suppress("ReturnCount")
    private fun verifyNegativeCycleExact(edge: Int, path: IntArray, stop: ExecutionControl): Boolean {
        var current = source[edge]
        var sumVal = BigFraction.ZERO
        var sumEps = 0L
        for (step in path) {
            stop.charge(1)
            if (stop() || step !in source.indices || !active[step] || target[step] != current) return false
            val w = exactWeights[step]
            stop.charge(exactWorkUnits(sumVal, w))
            sumVal += w
            sumEps = addExactOrNull(sumEps, if (strict[step]) -1L else 0L) ?: return false
            current = source[step]
        }
        if (current != target[edge]) return false
        val w = exactWeights[edge]
        stop.charge(exactWorkUnits(sumVal, w))
        val cycleEps = addExactOrNull(sumEps, if (strict[edge]) -1L else 0L) ?: return false
        return isNegativeInfExact(sumVal + w, cycleEps)
    }

    @Suppress("ReturnCount")
    fun extractWitness(zeroNode: Int, stop: ExecutionControl): Array<BigFraction>? = if (useLong) {
        extractWitnessLong(zeroNode, stop)
    } else {
        extractWitnessExact(zeroNode, stop)
    }

    @Suppress("ReturnCount")
    private fun extractWitnessLong(zeroNode: Int, stop: ExecutionControl): Array<BigFraction>? {
        val weights = checkNotNull(longWeights)
        val baseVal = potVal[zeroNode]
        val baseEps = potEps[zeroNode]
        var anyStrictOffset = false
        for (i in 0 until numNodes) {
            stop.charge(1)
            if (stop()) return null
            if (potEps[i] != baseEps) {
                anyStrictOffset = true
                break
            }
        }
        if (!anyStrictOffset) {
            val denBig = bigIntOf(scaleDen)
            return Array(numNodes) { i ->
                stop.charge(1)
                if (stop()) return null
                val diff = subExactOrNull(potVal[i], baseVal)
                if (diff != null) BigFraction.of(diff, scaleDen)
                else BigFraction.of(bigIntOf(potVal[i]) - bigIntOf(baseVal), denBig)
            }
        }
        var minRatio: BigFraction? = null
        for (i in 0 until activeTrail.size) {
            stop.charge(1)
            if (stop()) return null
            val e = activeTrail[i]
            val u = source[e]
            val v = target[e]
            val deltaEps = bigIntOf(potEps[v]) - bigIntOf(potEps[u])
            if (deltaEps.signum() <= 0) continue
            val slack = bigIntOf(weights[e]) - (bigIntOf(potVal[v]) - bigIntOf(potVal[u]))
            if (slack.signum() <= 0) return null
            val ratio = BigFraction.of(slack, deltaEps)
            if (minRatio == null || ratio < minRatio) minRatio = ratio
        }
        val deltaScaled = chooseDelta(minRatio)
        val invDen = if (scaleDen == 1L) BigFraction.ONE else BigFraction.of(1L, scaleDen)
        return Array(numNodes) { i ->
            stop.charge(2)
            if (stop()) return null
            val pDiff = BigFraction.of(bigIntOf(potVal[i]) - bigIntOf(baseVal), BIG_ONE)
            val kDiff = bigIntOf(potEps[i]) - bigIntOf(baseEps)
            val scaled = if (kDiff.signum() == 0) pDiff else pDiff + BigFraction.of(kDiff, BIG_ONE) * deltaScaled
            if (scaleDen == 1L) scaled else scaled * invDen
        }
    }

    @Suppress("ReturnCount")
    private fun extractWitnessExact(zeroNode: Int, stop: ExecutionControl): Array<BigFraction>? {
        val baseVal = exactPotVal[zeroNode]
        val baseEps = potEps[zeroNode]
        var anyStrictOffset = false
        for (i in 0 until numNodes) {
            stop.charge(1)
            if (stop()) return null
            if (potEps[i] != baseEps) {
                anyStrictOffset = true
                break
            }
        }
        if (!anyStrictOffset) {
            return Array(numNodes) { i ->
                stop.charge(exactWorkUnits(exactPotVal[i], baseVal))
                if (stop()) return null
                exactPotVal[i] - baseVal
            }
        }
        var minRatio: BigFraction? = null
        for (i in 0 until activeTrail.size) {
            stop.charge(1)
            if (stop()) return null
            val e = activeTrail[i]
            val u = source[e]
            val v = target[e]
            val deltaEps = bigIntOf(potEps[v]) - bigIntOf(potEps[u])
            if (deltaEps.signum() <= 0) continue
            val w = exactWeights[e]
            stop.charge(exactWorkUnits(exactPotVal[v], exactPotVal[u]) + exactWorkUnits(w, exactPotVal[v]))
            val slack = w - (exactPotVal[v] - exactPotVal[u])
            if (slack.signum() <= 0) return null
            val ratio = slack * BigFraction.of(BIG_ONE, deltaEps)
            if (minRatio == null || ratio < minRatio) minRatio = ratio
        }
        val delta = chooseDelta(minRatio)
        return Array(numNodes) { i ->
            val pDiff = exactPotVal[i] - baseVal
            val kDiff = bigIntOf(potEps[i]) - bigIntOf(baseEps)
            stop.charge(exactWorkUnits(pDiff, delta))
            if (stop()) return null
            if (kDiff.signum() == 0) pDiff else pDiff + BigFraction.of(kDiff, BIG_ONE) * delta
        }
    }

    private fun recenterLongPotentials(): Boolean {
        if (numNodes == 0) return true
        val valShift = midpointOrNull(potVal) ?: return false
        val epsShift = midpointOrNull(potEps) ?: return false
        for (i in 0 until numNodes) {
            potVal[i] -= valShift
            potEps[i] -= epsShift
        }
        return true
    }

    private fun recenterExactEps(): Boolean {
        if (numNodes == 0) return true
        val epsShift = midpointOrNull(potEps) ?: return false
        for (i in 0 until numNodes) potEps[i] -= epsShift
        return true
    }

    private fun promoteToExact() {
        if (!useLong) return
        exactPotVal = Array(numNodes) { i -> BigFraction.of(potVal[i], scaleDen) }
        useLong = false
    }

    private fun linkActive(edge: Int, level: Int) {
        val u = source[edge]
        active[edge] = true
        sccValid = false
        val oldHead = activeHead[u]
        activeNext[edge] = oldHead
        activePrev[edge] = -1
        if (oldHead >= 0) activePrev[oldHead] = edge
        activeHead[u] = edge
        activeTrail.add(edge)
        activeLevels.add(level)
    }

    private fun unlinkActive(edge: Int) {
        val u = source[edge]
        val prev = activePrev[edge]
        val next = activeNext[edge]
        if (prev >= 0) activeNext[prev] = next else activeHead[u] = next
        if (next >= 0) activePrev[next] = prev
        activePrev[edge] = -1
        activeNext[edge] = -1
        active[edge] = false
        sccValid = false
    }

    internal companion object {
        private val EMPTY_ENDPOINTS = IntArrayList()
        private val EMPTY_INT_ARRAY = IntArray(0)
        private val EMPTY_BOOLEAN_ARRAY = BooleanArray(0)

        fun create(
            fragment: RealDifferenceFragment,
            scale: RealDifferenceLongScale?,
            stop: ExecutionControl,
        ): RealDifferenceEngine? {
            val edgeCount = fragment.edges.size
            val source = IntArray(edgeCount)
            val target = IntArray(edgeCount)
            val strict = BooleanArray(edgeCount)
            val exactWeights = Array(edgeCount) { BigFraction.ZERO }
            for (i in 0 until edgeCount) {
                stop.charge(2)
                if (stop()) return null
                val edge = fragment.edges[i]
                val s = fragment.nodeOf(edge.source)
                val t = fragment.nodeOf(edge.target)
                if (s < 0 || t < 0) return null
                source[i] = s
                target[i] = t
                strict[i] = edge.strict
                exactWeights[i] = edge.bound
            }
            stop.charge(edgeCount * 6L + fragment.numNodes * 10L)
            if (stop()) return null
            return RealDifferenceEngine(
                numNodes = fragment.numNodes,
                source = source,
                target = target,
                strict = strict,
                exactWeights = exactWeights,
                scaleDen = scale?.denominator ?: 0L,
                longWeights = scale?.edgeWeights,
            )
        }
    }
}

private fun chooseDelta(minRatio: BigFraction?): BigFraction = when {
    minRatio == null || minRatio > BigFraction.ONE -> BigFraction.ONE
    else -> minRatio * HALF
}

private fun computeLongReduced(potU: Long, weight: Long, potV: Long): Long? {
    val first = addExactOrNull(potU, weight) ?: return null
    return subExactOrNull(first, potV)
}

private fun midpointOrNull(values: LongArray): Long? {
    var min = values[0]
    var max = values[0]
    for (i in 1 until values.size) {
        val v = values[i]
        if (v < min) min = v
        if (v > max) max = v
    }
    val span = subExactOrNull(max, min) ?: return null
    return min + (span ushr 1)
}

private fun exactWorkUnits(a: BigFraction, b: BigFraction): Long {
    val bits = a.maxBitLength().toLong() + b.maxBitLength().toLong()
    return 1L + bits / Long.SIZE_BITS
}
