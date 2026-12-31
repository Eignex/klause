package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.StrongComponentScratch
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

internal sealed interface DifferenceActivation {
    enum class Consistent : DifferenceActivation { AlreadyActive, Slack, Implied, OrderedTight, Tight }

    class Conflict(val cycleEdges: IntArray) : DifferenceActivation

    data object Abandoned : DifferenceActivation
}

// Potentials of the difference constraints `to - from <= c` (eps = 0) and `to - from < c` (eps = -1) over
// infinitesimal weights `(c, eps)` representing `c + eps * delta` for arbitrarily small `delta > 0`.
// Incremental potential engine using Cotton and Maler's reduced-weight Dijkstra
// (SAT 2006, https://doi.org/10.1007/11814948_19). Operates in scaled 64-bit integer space when a
// common denominator fits safely, promoting seamlessly to arbitrary-precision BigFraction on overflow.
// Integer constraints have no strict edges, so their potentials and witnesses stay integral.
@Suppress("TooManyFunctions", "LongParameterList")
internal class DifferenceEngine private constructor(
    private val system: DifferenceSystem<*>,
    source: IntArray,
    target: IntArray,
    strict: BooleanArray,
    private var lane: DifferenceLane,
    hasStrictEdge: Boolean,
    private val exactEdgeBound: (Int) -> BigFraction,
    private val exactDiseqBound: (Int) -> BigFraction,
) {
    var source: IntArray = source
        private set
    var target: IntArray = target
        private set
    var strict: BooleanArray = strict
        private set
    val numNodes: Int = system.numNodes
    private var hasStrictEdge: Boolean = hasStrictEdge
    private var tightGraph: DifferenceTightGraph? =
        if (lane is LongDifferenceLane && system.disequalities.isNotEmpty()) {
            DifferenceTightGraph(numNodes, source.size)
        } else {
            null
        }
    private var tightSeed: DifferenceTightGraph? = null
    private var tightSeedPos = 0
    private var active = BooleanArray(source.size)
    private val activeHead = IntArray(numNodes) { -1 }
    private var activeNext = IntArray(source.size) { -1 }
    private var activePrev = IntArray(source.size) { -1 }
    private val activeTrail = IntArrayList()
    private val activeLevels = IntArrayList()

    private val scratch = DifferencePathScratch(numNodes)
    private val settledNodes = IntArrayList()
    private val bfsQueue = IntArray(numNodes)
    private val bfsVisited = GenerationMarks(numNodes)
    private val bfsPred = IntArray(numNodes)
    private var bfsFrom = -1
    private var bfsTo = -1
    private var bfsHead = 0
    private var bfsTail = 0
    private var bfsNode = -1
    private var bfsEdge = -1
    private var bfsFound = false
    private var cachedPathFrom = -1
    private var cachedPathTo = -1
    private var cachedPath: IntArray? = null
    private var cachedReversePath: IntArray? = null
    private var sccValid = false
    private var sccId: IntArray = EMPTY_INT_ARRAY
    private var sccOrder: IntArray = EMPTY_INT_ARRAY
    private var sccStart: IntArray = EMPTY_INT_ARRAY
    private var sccNodes: IntArray = EMPTY_INT_ARRAY
    private var sccEnd: IntArray = EMPTY_INT_ARRAY
    private val dirtySccNodes = IntArrayList()
    private val dirtySccRoots = IntArrayList()
    private var components: StrongComponentScratch? = null

    var edgeCount: Int = source.size
        private set
    var potentialRevision: Long = 0L
        private set
    var sccRevision: Long = 0L
        private set

    fun isActive(edge: Int): Boolean = active[edge]

    fun appendEdge(sourceNode: Int, targetNode: Int, bound: BigFraction, isStrict: Boolean): Int {
        val index = edgeCount
        if (index >= source.size) {
            val nextSize = maxOf(index + 1, source.size * 2)
            source = source.copyOf(nextSize)
            target = target.copyOf(nextSize)
            strict = strict.copyOf(nextSize)
            active = active.copyOf(nextSize)
            val prevNext = activeNext
            activeNext = IntArray(nextSize) { if (it < prevNext.size) prevNext[it] else -1 }
            val prevPrev = activePrev
            activePrev = IntArray(nextSize) { if (it < prevPrev.size) prevPrev[it] else -1 }
            tightGraph?.grow(nextSize)
            tightSeed = null
            tightSeedPos = 0
        }
        source[index] = sourceNode
        target[index] = targetNode
        strict[index] = isStrict
        if (isStrict) hasStrictEdge = true
        edgeCount = index + 1
        if (!lane.appendEdge(index, bound, strict, system.weightRoom)) {
            lane = checkNotNull(lane.promoted(edgeCount, strict, exactEdgeBound, exactDiseqBound))
            disableTightTracking()
            potentialRevision++
            invalidateBfs()
        }
        return index
    }

    fun appendDisequality(index: Int, bound: BigFraction) {
        if (!lane.appendDisequality(index, bound, system.weightRoom)) {
            lane = checkNotNull(lane.promoted(edgeCount, strict, exactEdgeBound, exactDiseqBound))
            disableTightTracking()
            potentialRevision++
            invalidateBfs()
        } else if (tightGraph == null && activeTrail.isEmpty() && lane is LongDifferenceLane) {
            tightGraph = DifferenceTightGraph(numNodes, source.size)
            tightSeed = null
            tightSeedPos = 0
        }
    }

    fun retractTo(level: Int) {
        while (!activeTrail.isEmpty() && activeLevels.last() > level) {
            val edge = activeTrail.last()
            activeTrail.truncateTo(activeTrail.size - 1)
            activeLevels.truncateTo(activeLevels.size - 1)
            unlinkActive(edge)
        }
    }

    fun activateEdge(edge: Int, level: Int, stop: ExecutionControl): DifferenceActivation {
        if (active[edge]) return DifferenceActivation.Consistent.AlreadyActive
        val result = repair(edge, stop) ?: if (lane.recenter()) {
            potentialRevision++
            invalidateBfs()
            repair(edge, stop)
        } else {
            null
        }
        if (result == null) {
            lane = lane.promoted(edgeCount, strict, exactEdgeBound, exactDiseqBound)
                ?: return DifferenceActivation.Abandoned
            disableTightTracking()
            potentialRevision++
            invalidateBfs()
            return activateEdge(edge, level, stop)
        }
        if (result is DifferenceActivation.Consistent) {
            linkActive(edge, level)
            if (result != DifferenceActivation.Consistent.Slack) {
                val tight = tightGraph
                if (tight != null && tight.link(edge, source[edge], target[edge]) && !sccValid) {
                    components?.clear()
                }
            }
            // A slack edge, an intra-SCC tight edge, or an order-preserving inter-SCC tight edge
            // preserves the component labels and reverse topological order.
            if (result == DifferenceActivation.Consistent.Tight) invalidateScc()
        }
        return result
    }

    // Moves the potentials so that they satisfy `edge` besides the active edges. Null when the lane cannot represent
    // a sum on the way, which leaves the potentials as they were.
    @Suppress("ReturnCount")
    private fun repair(edge: Int, stop: ExecutionControl): DifferenceActivation? {
        val u = source[edge]
        val v = target[edge]
        val accounting = stop.accounting
        lane.clear()
        if (!lane.reduce(edge, u, v, accounting)) return null
        if (lane.reducedIsZero()) {
            return when {
                sameZeroReducedScc(u, v) -> DifferenceActivation.Consistent.Implied
                preservesZeroReducedOrder(u, v) -> DifferenceActivation.Consistent.OrderedTight
                else -> DifferenceActivation.Consistent.Tight
            }
        }
        if (!lane.reducedIsNegative()) return DifferenceActivation.Consistent.Slack
        if (!lane.raiseLimit()) return null
        scratch.begin(v, EMPTY_ENDPOINTS, lane.exact, stop)
        settledNodes.clear()
        val completion = scratch.settle(stop) { x ->
            settledNodes.add(x)
            if (x == u) {
                scratch.completion = DifferencePathCompletion.Completed
                val path = scratch.pathTo(u, source, stop) ?: return DifferenceActivation.Abandoned
                return DifferenceActivation.Conflict(path + edge)
            }
            relax(
                x, scratch, bounded = true, stop, accounting,
                interrupted = { return DifferenceActivation.Abandoned },
                undecided = { return null },
            )
        }
        if (completion == DifferencePathCompletion.Abandoned) return DifferenceActivation.Abandoned
        return if (lane.shift(settledNodes, scratch, accounting)) {
            val tight = tightGraph
            if (tight != null) {
                val updated = tight.updateAfterShift(
                    settledNodes, scratch, source, target, activeHead, activeNext,
                    strict, hasStrictEdge, lane as LongDifferenceLane, stop,
                )
                if (!updated) {
                    tightGraph = null
                    tightSeed = null
                    tightSeedPos = 0
                } else if (!sccValid) {
                    components?.clear()
                }
            }
            potentialRevision++
            invalidateBfs()
            DifferenceActivation.Consistent.Tight
        } else {
            null
        }
    }

    // Checks whether the current feasible potential satisfies `x[t] - x[s] == bound` exactly in
    // `(value, eps)` space. Only when it does can active edges possibly force the equality.
    fun matchesDisequalityBound(s: Int, t: Int, index: Int): Boolean =
        lane.matchesDisequalityBound(s, t, index)

    @Suppress("LongParameterList", "ReturnCount")
    fun advanceConsistentSccDisequalities(
        scc: Int,
        sccEnd: Int,
        nodePos: Int,
        diseq: Int,
        activeDiseqBySourceHead: IntArray,
        activeDiseqBySourceNext: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Long {
        if (!sccValid || nodePos >= sccEnd) return packSccCursor(nodePos, diseq)
        if (sccStart[scc] < 0) {
            val budget = stop.unmeteredSteps()
            if (budget <= 0) return packSccCursor(nodePos, diseq)
            val start = if (diseq >= 0) {
                diseq
            } else {
                val head = activeDiseqBySourceHead[scc]
                if (head < 0) {
                    stop.consumeUnmeteredSteps(1)
                    return packSccCursor(sccEnd, -1)
                }
                head
            }
            val next = lane.advanceConsistentDisequalityChain(
                scc, scc, start, hasStrictEdge, sccId, activeDiseqBySourceNext, diseqTarget, stop,
            )
            return if (next < 0) packSccCursor(sccEnd, -1) else packSccCursor(nodePos, next)
        }
        return lane.advanceConsistentSccDisequalities(
            scc, sccEnd, nodePos, diseq, hasStrictEdge, sccId, sccNodes,
            activeDiseqBySourceHead, activeDiseqBySourceNext, diseqTarget, stop,
        )
    }

    @Suppress("LongParameterList")
    fun advanceConsistentActiveDisequalities(
        start: Int,
        activeDiseq: IntArrayList,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
    ): Int {
        if (!sccValid || start >= activeDiseq.size) return start
        return lane.advanceConsistentActiveDisequalities(
            start, activeDiseq.size, hasStrictEdge, sccId, activeDiseq, diseqSource, diseqTarget, stop,
        )
    }

    // BFS over active edges with zero reduced weight `(0, 0)`. Under a feasible potential every active
    // edge has non-negative reduced weight, so a zero-reduced-weight path from `from` to `to` exists
    // iff `x[to] - x[from] <= p[to] - p[from]` is entailed by the active edges.
    @Suppress("ReturnCount")
    fun zeroReducedPath(from: Int, to: Int, stop: ExecutionControl): IntArray? {
        if (from == to) return IntArray(0)
        if (stop()) return null
        cachedZeroReducedPath(from, to)?.let { return it }
        if (bfsFrom != from || bfsTo != to) beginBfs(from, to)
        if (bfsFound) return finishBfsPath(from, to, stop)
        val accounting = stop.accounting
        val sameScc = sccValid && sccId[from] == sccId[to]
        while (bfsNode >= 0 || bfsHead < bfsTail) {
            if (bfsNode < 0) {
                if (stop()) return null
                bfsNode = bfsQueue[bfsHead++]
                bfsEdge = tightGraph?.outHead?.get(bfsNode) ?: activeHead[bfsNode]
            }
            if (expandBfsNode(to, sameScc, stop, accounting)) {
                return if (bfsFound) finishBfsPath(from, to, stop) else null
            }
        }
        clearBfsWalk()
        return null
    }

    private fun cachedZeroReducedPath(from: Int, to: Int): IntArray? = when {
        from == cachedPathFrom && to == cachedPathTo -> cachedPath
        from == cachedPathTo && to == cachedPathFrom -> cachedReversePath
        else -> null
    }

    private fun beginBfs(from: Int, to: Int) {
        bfsVisited.clear()
        bfsFrom = from
        bfsTo = to
        bfsHead = 0
        bfsTail = 0
        bfsNode = -1
        bfsEdge = -1
        bfsFound = false
        bfsVisited.add(from)
        bfsPred[from] = -1
        bfsQueue[bfsTail++] = from
    }

    @Suppress("ReturnCount")
    private fun expandBfsNode(to: Int, sameScc: Boolean, stop: ExecutionControl, accounting: WorkMeter?): Boolean {
        val x = bfsNode
        var e = bfsEdge
        val tight = tightGraph
        val nextArray = tight?.outNext ?: activeNext
        while (e >= 0) {
            accounting?.charge(1)
            if (stop()) {
                bfsEdge = e
                return true
            }
            val edge = e
            e = nextArray[edge]
            val y = target[edge]
            if (y in bfsVisited || (sameScc && sccId[y] != sccId[to])) continue
            if (tight == null && !lane.isTight(edge, x, y, accounting)) continue
            bfsVisited.add(y)
            bfsPred[y] = edge
            if (y == to) {
                bfsEdge = e
                bfsFound = true
                return true
            }
            bfsQueue[bfsTail++] = y
        }
        bfsNode = -1
        bfsEdge = -1
        return false
    }

    private fun finishBfsPath(from: Int, to: Int, stop: ExecutionControl): IntArray? {
        val path = extractBfsPath(from, to, stop) ?: return null
        if (cachedPath != null && cachedPathFrom == to && cachedPathTo == from) {
            cachedReversePath = path
        } else {
            cachedPathFrom = from
            cachedPathTo = to
            cachedPath = path
            cachedReversePath = null
        }
        clearBfsWalk()
        return path
    }

    private fun clearBfsWalk() {
        bfsFrom = -1
        bfsTo = -1
        bfsHead = 0
        bfsTail = 0
        bfsNode = -1
        bfsEdge = -1
        bfsFound = false
    }

    private fun invalidateBfs() {
        clearBfsWalk()
        cachedPathFrom = -1
        cachedPathTo = -1
        cachedPath = null
        cachedReversePath = null
    }

    @Suppress("ReturnCount")
    private fun extractBfsPath(from: Int, to: Int, stop: ExecutionControl): IntArray? {
        val path = IntArrayList()
        var current = to
        while (current != from) {
            stop.charge(1)
            if (stop() || path.size >= numNodes) return null
            val edge = bfsPred[current]
            if (edge !in 0 until edgeCount) return null
            path.add(edge)
            current = source[edge]
        }
        return path.toIntArray()
    }

    // Labels the strongly connected components of the zero-reduced-weight active subgraph `G_0`. Under feasible
    // potentials, both zero-reduced paths `s -> t` and `t -> s` exist iff `s` and `t` belong to the same SCC of `G_0`.
    @Suppress("ReturnCount")
    fun ensureZeroReducedScc(stop: ExecutionControl): Boolean {
        if (sccValid) return true
        if (stop()) return false
        val tarjan = components ?: StrongComponentScratch(numNodes).also {
            components = it
            sccId = IntArray(numNodes) { node -> node }
            sccOrder = IntArray(numNodes)
            sccStart = IntArray(numNodes) { -1 }
            sccNodes = IntArray(numNodes)
            sccEnd = IntArray(numNodes)
        }
        val tight = tightGraph ?: (lane as? LongDifferenceLane)?.let { longLane ->
            seedTightGraph(longLane, stop) ?: return false
        }
        val completed = if (tight != null) {
            tight.resumeCoreStrongComponents(
                tarjan, target, sccId, sccOrder, sccStart, sccEnd, sccNodes,
                dirtySccNodes, dirtySccRoots, stop,
            )
        } else {
            resumeActiveStrongComponents(tarjan, stop)
        }
        if (!completed) return false
        sccValid = true
        sccRevision++
        return true
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun resumeActiveStrongComponents(tarjan: StrongComponentScratch, stop: ExecutionControl): Boolean {
        if (tarjan.activeTotal != numNodes) tarjan.reset(numNodes)
        val index = tarjan.index
        val lowlink = tarjan.lowlink
        val onStack = tarjan.onStack
        val tarjanStack = tarjan.tarjanStack
        val callStack = tarjan.callStack
        val iterStack = tarjan.iterStack
        val accounting = stop.accounting
        var start = tarjan.start
        var depth = tarjan.depth
        var stackTop = tarjan.stackTop
        var nextIndex = tarjan.nextIndex
        var nextScc = tarjan.nextScc
        var memberCount = tarjan.memberCount
        var entered = -1
        var budget = stop.unmeteredSteps()
        var budgetStart = budget
        while (true) {
            if (depth < 0) {
                while (start < numNodes && index[start] != -1) start++
                if (start >= numNodes) {
                    if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                    tarjan.clear()
                    return true
                }
                if (budget > 0) {
                    budget--
                } else {
                    if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                    if (stop()) {
                        tarjan.save(start, depth, stackTop, nextIndex, nextScc, memberCount)
                        return false
                    }
                    budget = stop.unmeteredSteps()
                    budgetStart = budget
                }
                accounting?.charge(1)
                entered = start
                start++
            }
            while (true) {
                if (entered >= 0) {
                    depth++
                    callStack[depth] = entered
                    iterStack[depth] = activeHead[entered]
                    index[entered] = nextIndex
                    lowlink[entered] = nextIndex
                    nextIndex++
                    tarjanStack[stackTop++] = entered
                    onStack[entered] = true
                    entered = -1
                }
                val v = callStack[depth]
                var cursor = iterStack[depth]
                var low = lowlink[v]
                while (cursor >= 0) {
                    if (budget > 0) {
                        budget--
                    } else {
                        if (budgetStart != budget) stop.consumeUnmeteredSteps(budgetStart - budget)
                        if (stop()) {
                            lowlink[v] = low
                            iterStack[depth] = cursor
                            tarjan.save(start, depth, stackTop, nextIndex, nextScc, memberCount)
                            return false
                        }
                        budget = stop.unmeteredSteps()
                        budgetStart = budget
                    }
                    accounting?.charge(1)
                    val edge = cursor
                    cursor = activeNext[edge]
                    val w = target[edge]
                    val wIdx = index[w]
                    if (wIdx != -1 && (!onStack[w] || wIdx >= low)) continue
                    if (!lane.isTight(edge, v, w, accounting)) continue
                    if (wIdx == -1) {
                        entered = w
                        break
                    }
                    low = wIdx
                }
                lowlink[v] = low
                if (entered >= 0) {
                    iterStack[depth] = cursor
                } else {
                    if (low == index[v]) {
                        val sccStartPos = memberCount
                        while (true) {
                            val member = tarjanStack[--stackTop]
                            onStack[member] = false
                            sccId[member] = nextScc
                            sccNodes[memberCount++] = member
                            if (member == v) break
                        }
                        sccStart[nextScc] = sccStartPos
                        sccEnd[nextScc] = memberCount
                        nextScc++
                    }
                    depth--
                    if (depth < 0) break
                    val parent = callStack[depth]
                    if (low < lowlink[parent]) lowlink[parent] = low
                }
            }
        }
    }

    private fun seedTightGraph(longLane: LongDifferenceLane, stop: ExecutionControl): DifferenceTightGraph? {
        val seed = tightSeed ?: DifferenceTightGraph(numNodes, source.size).also {
            tightSeed = it
            tightSeedPos = 0
        }
        tightSeedPos = seed.seedFromActive(
            activeTrail, tightSeedPos, source, target, strict, hasStrictEdge, longLane, stop,
        )
        if (tightSeedPos < activeTrail.size) return null
        tightGraph = seed
        tightSeed = null
        tightSeedPos = 0
        return seed
    }

    private fun disableTightTracking() {
        tightGraph = null
        dirtySccNodes.clear()
        dirtySccRoots.clear()
        invalidateScc()
    }

    private fun invalidateScc() {
        sccValid = false
        components?.clear()
        tightSeed = null
        tightSeedPos = 0
    }

    fun sameZeroReducedScc(s: Int, t: Int): Boolean = s == t || (sccValid && sccId[s] == sccId[t])

    fun zeroReducedSccOf(node: Int): Int = sccId[node]

    fun zeroReducedSccStart(scc: Int): Int = if (sccStart[scc] >= 0) sccStart[scc] else numNodes + scc

    fun zeroReducedSccEnd(scc: Int): Int = if (sccStart[scc] >= 0) sccEnd[scc] else numNodes + scc + 1

    fun zeroReducedSccNode(position: Int): Int = if (position < numNodes) sccNodes[position] else position - numNodes

    // Tarjan labels components in reverse topological order, so an edge `u -> v` moving strictly
    // downward preserves that order and cannot close a zero-reduced cycle.
    private fun preservesZeroReducedOrder(u: Int, v: Int): Boolean {
        if (!sccValid) return false
        val tight = tightGraph
        return tight?.preservesOrder(u, v, sccOrder) ?: (sccId[v] < sccId[u])
    }

    fun prepareOpenBucket(origin: Int, paths: DifferencePathScratch) {
        paths.prepare(origin, lane.exact)
    }

    // Checks whether open `edge` into `paths.origin` is violated by the current feasible potential
    // (`gamma(e) < (0, 0)`). When violated, registers `source[edge]` as a required endpoint and
    // raises `paths`'s pruning limit to at least `-gamma(e)`.
    fun recordOpenBucketEdge(edge: Int, paths: DifferencePathScratch, stop: ExecutionControl): Boolean {
        val src = source[edge]
        val reduced = lane.reduce(edge, src, paths.origin, stop.accounting)
        if (reduced && !lane.reducedIsNegative()) return false
        paths.addEndpoint(src)
        if (!reduced || !lane.raiseLimitInto(paths)) paths.bounded = false
        return true
    }

    // Starts or resumes bounded reduced-weight Dijkstra on `paths` prepared by `prepareOpenBucket`
    // and `recordOpenBucketEdge`.
    @Suppress("ReturnCount")
    fun resumeOpenBucketPaths(paths: DifferencePathScratch, stop: ExecutionControl): DifferencePathCompletion {
        val accounting = stop.accounting
        lane.clear()
        if (paths.bounded) lane.restoreLimitFrom(paths)
        if (!paths.reached(paths.origin)) paths.startSearch(stop)
        if (paths.activeNode >= 0) {
            relaxFrom(
                paths.activeNode, paths.activeEdge, paths, paths.bounded, stop, accounting,
                interrupted = { edge ->
                    paths.activeEdge = edge
                    return DifferencePathCompletion.Abandoned.also { paths.completion = it }
                },
                undecided = {
                    paths.activeNode = -1
                    paths.activeEdge = -1
                    return DifferencePathCompletion.Declined.also { paths.completion = it }
                },
            )
            paths.activeNode = -1
            paths.activeEdge = -1
        }
        return paths.settle(stop) { x ->
            paths.activeNode = x
            val first = activeHead[x]
            paths.activeEdge = first
            relaxFrom(
                x, first, paths, paths.bounded, stop, accounting,
                interrupted = { edge ->
                    paths.activeEdge = edge
                    return DifferencePathCompletion.Abandoned.also { paths.completion = it }
                },
                undecided = {
                    paths.activeNode = -1
                    paths.activeEdge = -1
                    return DifferencePathCompletion.Declined.also { paths.completion = it }
                },
            )
            paths.activeNode = -1
            paths.activeEdge = -1
        }
    }

    // Filters open edges into `origin` to those violated by the current feasible potential
    // (`gamma(e) < (0, 0)`), then runs bounded reduced-weight Dijkstra pruned at `max(-gamma(e))`.
    // Edges already satisfied by the current potential cannot close a negative cycle.
    @Suppress("ReturnCount")
    fun shortestPathsForOpenBucket(
        origin: Int,
        openEdges: IntArrayList,
        violatedEdges: IntArrayList,
        paths: DifferencePathScratch,
        stop: ExecutionControl,
    ): DifferencePathCompletion {
        violatedEdges.clear()
        prepareOpenBucket(origin, paths)
        val accounting = stop.accounting
        for (i in 0 until openEdges.size) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned.also { paths.completion = it }
            val edge = openEdges[i]
            if (recordOpenBucketEdge(edge, paths, stop)) violatedEdges.add(edge)
        }
        if (violatedEdges.isEmpty()) return DifferencePathCompletion.Declined.also { paths.completion = it }
        return resumeOpenBucketPaths(paths, stop)
    }

    // Relaxes the active edges out of the settled node `x`, keeping distances below the limit when `bounded`.
    @Suppress("LongParameterList")
    private inline fun relax(
        x: Int,
        paths: DifferencePathScratch,
        bounded: Boolean,
        stop: ExecutionControl,
        accounting: WorkMeter?,
        interrupted: () -> Nothing,
        undecided: () -> Nothing,
    ) = relaxFrom(x, activeHead[x], paths, bounded, stop, accounting, { interrupted() }, undecided)

    @Suppress("LongParameterList")
    private inline fun relaxFrom(
        x: Int,
        firstEdge: Int,
        paths: DifferencePathScratch,
        bounded: Boolean,
        stop: ExecutionControl,
        accounting: WorkMeter?,
        interrupted: (Int) -> Nothing,
        undecided: () -> Nothing,
    ) {
        var e = firstEdge
        while (e >= 0) {
            accounting?.charge(1)
            if (stop()) interrupted(e)
            val y = target[e]
            if (!paths.settled(y)) {
                when (lane.offer(e, x, y, paths, bounded, accounting)) {
                    DifferenceOffer.Improved -> paths.reach(y, e, stop)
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
        paths: DifferencePathScratch,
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
            if (stop() || step !in 0 until edgeCount || !active[step] || target[step] != current) return false
            if (!lane.addWeight(step, accounting)) return false
            current = source[step]
        }
        return current == target[edge] && lane.addWeight(edge, accounting) && lane.sumIsNegative()
    }

    // Whether `other` holds exactly when `edge` does not.
    fun isExactComplement(edge: Int, other: Int): Boolean {
        if (source[other] != target[edge] || target[other] != source[edge]) return false
        val negated = exactEdgeBound(edge).negated()
        return if (system.integral) {
            exactEdgeBound(other) == negated - BigFraction.ONE
        } else {
            strict[other] != strict[edge] && exactEdgeBound(other) == negated
        }
    }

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
                value + BigFraction.ofInteger(bigIntOf(eps[node]) - bigIntOf(eps[zeroNode])) * delta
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
            val weight = exactEdgeBound(e)
            stop.charge(lane.work(weight, difference))
            val slack = weight - difference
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
        integralOnly: Boolean = false,
    ): Array<BigFraction>? = extractWitness(
        zeroNode, activeDiseq, diseqSource, diseqTarget, stop,
        diseqBound = { disequalities[it].bound },
        integralOnly = integralOnly,
    )

    @Suppress("ReturnCount", "LongParameterList")
    fun extractWitness(
        zeroNode: Int,
        activeDiseq: IntIndexedCollection,
        diseqSource: IntArray,
        diseqTarget: IntArray,
        stop: ExecutionControl,
        diseqBound: (Int) -> BigFraction = exactDiseqBound,
        integralOnly: Boolean = false,
    ): Array<BigFraction>? {
        val base = extractWitness(zeroNode, stop) ?: return null
        if (activeDiseq.isEmpty()) return base
        var violated = false
        for (i in 0 until activeDiseq.size) {
            val dIdx = activeDiseq[i]
            val s = diseqSource[dIdx]
            val t = diseqTarget[dIdx]
            val bound = diseqBound(dIdx)
            if (stop.stoppedAfter(exactWorkUnits(base[t], base[s]) + exactWorkUnits(base[t], bound))) return null
            if (base[t] - base[s] == bound) {
                violated = true
                break
            }
        }
        if (!violated) return base
        if (!ensureZeroReducedScc(stop)) return null
        val ranks = tightGraph?.denseRanks(sccOrder) ?: sccId
        // Ranks assign SCCs in reverse topological order of the zero-reduced active graph G_0:
        // every edge u -> v in G_0 satisfies ranks[v] <= ranks[u], so shifting node v by +alpha * ranks[v]
        // preserves every G_0 edge for all alpha > 0 while separating endpoints in distinct SCCs.
        var upperBound: BigFraction? = null
        for (i in 0 until activeTrail.size) {
            val e = activeTrail[i]
            val u = source[e]
            val v = target[e]
            val dr = ranks[v] - ranks[u]
            if (dr <= 0) continue
            val w = exactEdgeBound(e)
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
            val bound = diseqBound(dIdx)
            val dr = ranks[t] - ranks[s]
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
        val alpha = if (integralOnly) {
            if (upperBound != null && upperBound <= BigFraction.ONE) return base
            BigFraction.ONE
        } else {
            chooseDelta(upperBound, BigFraction.ONE)
        }
        val zeroRank = ranks[zeroNode]
        return Array(numNodes) { i ->
            val shift = ranks[i] - zeroRank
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
        val oldHead = activeHead[u]
        activeNext[edge] = oldHead
        activePrev[edge] = -1
        if (oldHead >= 0) activePrev[oldHead] = edge
        activeHead[u] = edge
        activeTrail.add(edge)
        activeLevels.add(level)
        if (tightSeed != null) {
            tightSeed = null
            tightSeedPos = 0
        }
        invalidateBfs()
    }

    private fun unlinkActive(edge: Int) {
        val u = source[edge]
        val v = target[edge]
        val prev = activePrev[edge]
        val next = activeNext[edge]
        if (prev >= 0) activeNext[prev] = next else activeHead[u] = next
        if (next >= 0) activePrev[next] = prev
        activePrev[edge] = -1
        activeNext[edge] = -1
        active[edge] = false
        val tight = tightGraph
        val wasTight = tight?.unlink(edge, u, v) ?: true
        val sameScc = sccValid && sccId[u] == sccId[v]
        potentialRevision++
        invalidateBfs()
        if (!sccValid || (wasTight && u != v && sameScc)) {
            invalidateScc()
        }
    }

    internal companion object {
        private val EMPTY_ENDPOINTS = IntArrayList()
        private val EMPTY_INT_ARRAY = IntArray(0)

        // Without an active edge any potentials are feasible. Those of `prior`, an engine over the same nodes, already
        // satisfy the edges active in it.
        @Suppress("LongParameterList")
        fun create(
            system: DifferenceSystem<*>,
            scale: DifferenceLongScale?,
            stop: ExecutionControl,
            prior: DifferenceEngine? = null,
            exactEdgeBound: (Int) -> BigFraction = system::exactBound,
            exactDiseqBound: (Int) -> BigFraction = { system.disequalities[it].bound },
        ): DifferenceEngine? {
            val edgeCount = system.edges.size
            val source = IntArray(edgeCount)
            val target = IntArray(edgeCount)
            val strict = BooleanArray(edgeCount)
            var hasStrict = false
            for (i in 0 until edgeCount) {
                if (stop.stoppedAfter(2)) return null
                val edge = system.edges[i]
                val s = system.nodeOf(edge.source)
                val t = system.nodeOf(edge.target)
                if (s < 0 || t < 0) return null
                source[i] = s
                target[i] = t
                strict[i] = edge.strict
                if (edge.strict) hasStrict = true
            }
            val numNodes = system.numNodes
            if (stop.stoppedAfter(edgeCount * 6L + numNodes * 10L)) return null
            val lane = if (scale != null) {
                val start = (prior?.lane as? LongDifferenceLane)?.takeIf { it.potential.size == numNodes }
                if (start != null && prior.hasStrictEdge) hasStrict = true
                LongDifferenceLane(
                    scale, strict,
                    start?.potentialEps?.copyOf() ?: LongArray(numNodes),
                    start?.potential?.copyOf() ?: LongArray(numNodes),
                )
            } else {
                ExactDifferenceLane(
                    edgeCount, exactEdgeBound, exactDiseqBound, strict,
                    LongArray(numNodes), Array(numNodes) { BigFraction.ZERO },
                )
            }
            return DifferenceEngine(system, source, target, strict, lane, hasStrict, exactEdgeBound, exactDiseqBound)
        }
    }
}

private fun chooseDelta(minRatio: BigFraction?, ceiling: BigFraction): BigFraction =
    if (minRatio == null || minRatio > ceiling) ceiling else minRatio * HALF
