package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.signum

private val HALF = BigFraction.of(1L, 2L)

internal sealed interface RealActivationResult {
    data object Consistent : RealActivationResult

    class Conflict(val cycleEdges: IntArray) : RealActivationResult

    data object Abandoned : RealActivationResult
}

// Potentials of the real difference constraints `to - from <= c` (eps = 0) and `to - from < c` (eps = -1) over
// infinitesimal weights `(c, eps)` representing `c + eps * delta` for arbitrarily small `delta > 0`.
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
    private var lane: DifferenceLane,
) {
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
        val result = repair(edge, stop) ?: if (lane.recenter()) repair(edge, stop) else null
        if (result == null) {
            lane = lane.promoted(exactWeights) ?: return RealActivationResult.Abandoned
            return activateEdge(edge, level, stop)
        }
        if (result === RealActivationResult.Consistent) linkActive(edge, level)
        return result
    }

    // Moves the potentials so that they satisfy `edge` besides the active edges. Null when the lane cannot represent
    // a sum on the way, which leaves the potentials as they were.
    @Suppress("ReturnCount")
    private fun repair(edge: Int, stop: ExecutionControl): RealActivationResult? {
        val u = source[edge]
        val v = target[edge]
        val accounting = stop.accounting
        lane.clear()
        if (!lane.reduce(edge, u, v, accounting)) return null
        if (!lane.reducedIsNegative()) return RealActivationResult.Consistent
        if (!lane.raiseLimit()) return null
        scratch.begin(v, EMPTY_ENDPOINTS, lane.exact, stop)
        settledNodes.clear()
        // The endpoint left pending is never planted, so the query ends at `u` or when nothing is left below the limit.
        val completion = scratch.settleEndpoints(1, scratch.queue, stop, { scratch.queue.pop(stop) }) { x ->
            settledNodes.add(x)
            if (x == u) {
                scratch.completion = DifferencePathCompletion.Completed
                val path = scratch.pathTo(u, source, stop) ?: return RealActivationResult.Abandoned
                return RealActivationResult.Conflict(path + edge)
            }
            relax(
                x, scratch, bounded = true, stop, accounting,
                interrupted = { return RealActivationResult.Abandoned },
                undecided = { return null },
            )
        }
        if (completion == DifferencePathCompletion.Abandoned) return RealActivationResult.Abandoned
        return if (lane.shift(settledNodes, scratch, accounting)) RealActivationResult.Consistent else null
    }

    // Checks whether the current feasible potential satisfies `x[t] - x[s] == bound` exactly in
    // `(value, eps)` space. Only when it does can active edges possibly force the equality.
    fun potentialEquals(s: Int, t: Int, exactBound: BigFraction, scaledBound: Long?): Boolean =
        lane.potentialEps[t] == lane.potentialEps[s] && lane.differenceEquals(s, t, exactBound, scaledBound)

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
        while (head < tail) {
            if (stop()) return null
            val x = bfsQueue[head++]
            var e = activeHead[x]
            while (e >= 0) {
                accounting?.charge(1)
                if (stop()) return null
                val y = target[e]
                if (bfsVisited[y] != mark && lane.isTight(e, x, y, accounting)) {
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
                    if (!lane.isTight(e, v, w, accounting)) continue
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
        paths: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        violatedEdges.clear()
        bucketNeeded.clear()
        lane.clear()
        val accounting = stop.accounting
        var bounded = true
        for (i in 0 until openEdges.size) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned
            val edge = openEdges[i]
            val reduced = lane.reduce(edge, source[edge], origin, accounting)
            if (reduced && !lane.reducedIsNegative()) continue
            violatedEdges.add(edge)
            bucketNeeded.add(source[edge])
            if (!reduced || !lane.raiseLimit()) bounded = false
        }
        if (violatedEdges.isEmpty()) return DifferencePathCompletion.Declined
        val pending = paths.begin(origin, bucketNeeded, lane.exact, stop)
        return paths.settleEndpoints(pending, paths.queue, stop, { paths.queue.pop(stop) }) { x ->
            relax(
                x, paths, bounded, stop, accounting,
                interrupted = { return DifferencePathCompletion.Abandoned.also { paths.completion = it } },
                undecided = { return DifferencePathCompletion.Declined },
            )
        }
    }

    // Relaxes the active edges out of the settled node `x`, keeping distances below the limit when `bounded`.
    @Suppress("LongParameterList")
    private inline fun relax(
        x: Int,
        paths: RealDifferencePathScratch,
        bounded: Boolean,
        stop: ExecutionControl,
        accounting: WorkMeter?,
        interrupted: () -> Nothing,
        undecided: () -> Nothing,
    ) {
        var e = activeHead[x]
        while (e >= 0) {
            accounting?.charge(1)
            if (stop()) interrupted()
            val y = target[e]
            if (!paths.settled(y)) {
                when (lane.offer(e, x, y, paths, bounded, accounting)) {
                    DifferenceOffer.Improved -> {
                        paths.reach(y)
                        paths.predecessor[y] = e
                        paths.queue.push(y, stop)
                    }

                    DifferenceOffer.Rejected -> Unit

                    DifferenceOffer.Undecided -> undecided()
                }
            }
            e = activeNext[e]
        }
    }

    // Whether the shortest path to the source of `edge` leaves its cycle through `origin` possibly negative. A sum
    // outside the lane rules nothing out; `verifyNegativeCycle` adds the weights themselves.
    fun mayCloseNegativeCycle(
        origin: Int,
        edge: Int,
        paths: RealDifferencePathScratch,
        stop: ExecutionControl,
    ): Boolean {
        val node = source[edge]
        return !lane.reduce(edge, node, origin, accounting = null) ||
            !lane.extend(paths, node, stop.accounting) || lane.sumIsNegative()
    }

    // The weights of a `Long` lane leave room for one sum over every node, so a simple cycle never leaves its range.
    @Suppress("ReturnCount")
    fun verifyNegativeCycle(edge: Int, path: IntArray, stop: ExecutionControl): Boolean {
        val accounting = stop.accounting
        var current = source[edge]
        lane.clear()
        for (step in path) {
            stop.charge(1)
            if (stop() || step !in source.indices || !active[step] || target[step] != current) return false
            if (!lane.addWeight(step, accounting)) return false
            current = source[step]
        }
        return current == target[edge] && lane.addWeight(edge, accounting) && lane.sumIsNegative()
    }

    fun isExactComplement(edge: Int, other: Int): Boolean =
        source[other] == target[edge] &&
            target[other] == source[edge] &&
            strict[other] != strict[edge] &&
            exactWeights[other] == exactWeights[edge].negated()

    @Suppress("ReturnCount")
    fun extractWitness(zeroNode: Int, stop: ExecutionControl): Array<BigFraction>? {
        val eps = lane.potentialEps
        var offset = false
        for (node in 0 until numNodes) {
            if (stop.stoppedAfter()) return null
            if (eps[node] != eps[zeroNode]) {
                offset = true
                break
            }
        }
        val delta = if (offset) strictDelta(stop) ?: return null else BigFraction.ZERO
        return Array(numNodes) { node ->
            val value = lane.difference(node, zeroNode)
            if (stop.stoppedAfter((if (offset) 2L else 1L) + lane.work(value, delta))) return null
            if (eps[node] == eps[zeroNode]) {
                value
            } else {
                value + BigFraction.of(bigIntOf(eps[node]) - bigIntOf(eps[zeroNode]), BIG_ONE) * delta
            }
        }
    }

    // A value of `delta` at which the potentials still satisfy every active edge.
    @Suppress("ReturnCount")
    private fun strictDelta(stop: ExecutionControl): BigFraction? {
        val eps = lane.potentialEps
        var minRatio: BigFraction? = null
        for (i in 0 until activeTrail.size) {
            if (stop.stoppedAfter()) return null
            val e = activeTrail[i]
            val rise = bigIntOf(eps[target[e]]) - bigIntOf(eps[source[e]])
            if (rise.signum() <= 0) continue
            val difference = lane.difference(target[e], source[e])
            stop.charge(lane.work(exactWeights[e], difference))
            val slack = exactWeights[e] - difference
            if (slack.signum() <= 0) return null
            val ratio = slack * BigFraction.of(BIG_ONE, rise)
            if (minRatio == null || ratio < minRatio) minRatio = ratio
        }
        return chooseDelta(minRatio, lane.unit)
    }

    @Suppress("ReturnCount", "LongParameterList")
    fun extractWitness(
        zeroNode: Int,
        activeDiseq: IntIndexedCollection,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        disequalities: List<RealDifferenceDisequality>,
        stop: ExecutionControl,
    ): Array<BigFraction>? {
        val base = extractWitness(zeroNode, stop) ?: return null
        if (activeDiseq.isEmpty()) return base
        var violated = false
        for (i in 0 until activeDiseq.size) {
            val dIdx = activeDiseq[i]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            val bound = disequalities[dIdx].bound
            if (stop.stoppedAfter(exactWorkUnits(base[t], base[s]) + exactWorkUnits(base[t], bound))) return null
            if (base[t] - base[s] == bound) {
                violated = true
                break
            }
        }
        if (!violated) return base
        if (!ensureZeroReducedScc(stop)) return null
        // Tarjan assigns SCC ids in reverse topological order of the zero-reduced active graph G_0:
        // every edge u -> v in G_0 satisfies sccId[v] <= sccId[u], so shifting node v by +alpha * sccId[v]
        // preserves every G_0 edge for all alpha > 0 while separating endpoints in distinct SCCs.
        var upperBound: BigFraction? = null
        for (i in 0 until activeTrail.size) {
            val e = activeTrail[i]
            val u = source[e]
            val v = target[e]
            val dr = sccId[v] - sccId[u]
            if (dr <= 0) continue
            val w = exactWeights[e]
            if (stop.stoppedAfter(exactWorkUnits(base[v], base[u]) + exactWorkUnits(w, base[v]))) return null
            val slack = w - (base[v] - base[u])
            if (slack.signum() <= 0) return null
            val ratio = slack * BigFraction.of(1L, dr.toLong())
            if (upperBound == null || ratio < upperBound) upperBound = ratio
        }
        for (i in 0 until activeDiseq.size) {
            val dIdx = activeDiseq[i]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            val bound = disequalities[dIdx].bound
            val dr = sccId[t] - sccId[s]
            if (stop.stoppedAfter(exactWorkUnits(base[t], base[s]) + exactWorkUnits(bound, base[t]))) return null
            val gap = bound - (base[t] - base[s])
            if (dr == 0) {
                if (gap.isZero) return null
            } else {
                val invDr = if (dr > 0) BigFraction.of(1L, dr.toLong()) else BigFraction.of(-1L, -dr.toLong())
                val forbidden = gap * invDr
                if (forbidden.signum() > 0 && (upperBound == null || forbidden < upperBound)) {
                    upperBound = forbidden
                }
            }
        }
        val alpha = chooseDelta(upperBound, BigFraction.ONE)
        val zeroScc = sccId[zeroNode]
        return Array(numNodes) { i ->
            val shift = sccId[i] - zeroScc
            if (shift == 0) {
                base[i]
            } else {
                val delta = BigFraction.ofLong(shift.toLong()) * alpha
                if (stop.stoppedAfter(exactWorkUnits(base[i], delta))) return null
                base[i] + delta
            }
        }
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
                if (stop.stoppedAfter(2)) return null
                val edge = fragment.edges[i]
                val s = fragment.nodeOf(edge.source)
                val t = fragment.nodeOf(edge.target)
                if (s < 0 || t < 0) return null
                source[i] = s
                target[i] = t
                strict[i] = edge.strict
                exactWeights[i] = edge.bound
            }
            if (stop.stoppedAfter(edgeCount * 6L + fragment.numNodes * 10L)) return null
            val potentialEps = LongArray(fragment.numNodes)
            return RealDifferenceEngine(
                numNodes = fragment.numNodes,
                source = source,
                target = target,
                strict = strict,
                exactWeights = exactWeights,
                lane = if (scale != null) {
                    LongDifferenceLane(scale.edgeWeights, scale.denominator, strict, potentialEps)
                } else {
                    ExactDifferenceLane(
                        exactWeights, strict, potentialEps, Array(fragment.numNodes) { BigFraction.ZERO },
                    )
                },
            )
        }
    }
}

private fun chooseDelta(minRatio: BigFraction?, ceiling: BigFraction): BigFraction =
    if (minRatio == null || minRatio > ceiling) ceiling else minRatio * HALF
