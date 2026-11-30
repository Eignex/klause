package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.CrossFactorPropagator
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.collectLevelsForVars
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

// Open heads per sweep, each costing at most one shortest-path search. Deferred heads stay queued; a
// delayed refutation leaves its edge open for Boolean search, so soundness is unaffected.
private const val HEAD_SWEEP_BUDGET = 64
private const val HUB_REFUTATION_FAILED = -1

// Joint propagation of a DifferenceSystem in the DPLL(T) shape: the asserted edges are consistent exactly
// when their graph admits a potential function, and an open guarded edge is refuted as soon as the
// asserted edges carry a path that would close a negative cycle through it. Deductions are explained by
// the guards on the forcing path or cycle.
//
// The constant node is measured, not walked: with every column bounded it has degree 2n and would make
// every search span the graph. Its edges stay in the system, but refreshZeroDistances measures distances
// to and from it once per sweep, and a head reads `d(y, x) = min(d(y ⇝ x), d(y ⇝ zero) + d(zero ⇝ x))`.
// This is exact because a shortest path visits the node at most once.
//
// Scott Cotton and Oded Maler, "Fast and Flexible Difference Constraint Propagation for DPLL(T)",
// SAT 2006, LNCS 4121, https://doi.org/10.1007/11814948_19.
internal class DifferenceSystemPropagator(
    edges: List<DifferenceEdge>,
    private val indexGuards: Map<Int, DifferenceIndexGuard>,
    intVars: IntArray,
    extentLinks: List<DifferenceExtentLink>,
) : CrossFactorPropagator {

    private val guards: IntArray
    private val tail: IntArray
    private val head: IntArray
    private val bound: LongArray
    private val numVertices: Int
    private val nodes: IntArray

    // Declared-range edges; the graph keeps them but no per-head search walks them.
    private val hub: BooleanArray

    private val zeroVertex: Int get() = numVertices - 1

    // Guarded edges bucketed by head vertex, so a bucket costs a single shortest-path search.
    private val bucketVertex: IntArray
    private val bucketStart: IntArray
    private val bucketEdge: IntArray
    private class ExtentPath(val origin: Int, val finish: Int, val link: DifferenceExtentLink)
    private val extentsByHead: Map<Int, List<ExtentPath>>
    private val upperSpans: List<ExtentPath>

    override val premiseIntVars: IntArray
    override val premiseFactors: IntArray
    override val initialIntEventWatches: IntArray?

    // Reverse index over every edge, narrowing a sweep to the heads an assertion could have moved.
    private val revStart: IntArray
    private val revEdge: IntArray

    // Per-solve state lives on refPayload because one propagator instance backs every portfolio arm. No
    // undo is needed: edge activity is re-read on every fire, and a potential feasible for a set stays
    // feasible for any subset.
    private class Session(
        state: PropagationState,
        numVertices: Int,
        tail: IntArray,
        head: IntArray,
        bound: LongArray,
        hub: BooleanArray,
        val guards: IntArray,
    ) {
        val graphWeights = if (bound.size == guards.size) bound else bound.copyOf()
        val graph = IncrementalDifferenceGraph(numVertices, tail, head, graphWeights, hub)
        val upper = if (bound.size == guards.size) null else UpperSync(state, bound.size - guards.size)
        val graphVisit: (() -> Unit)? get() = upper?.takeIf { it.used }?.visit
        val pending = IntArrayList()
        val pendingTails = IntArrayList()
        val pendingExtents = ArrayList<ExtentPath>()
        var reason: IntArray? = null

        // Bumped only when an edge is asserted, the one way a path can shorten.
        var assertVersion: Int = 0
        var sweptVersion: Int = -1
        var sweptDecisions: Int = -1

        // Tails of the edges asserted since the last sweep.
        val newTails = IntArrayList()

        private val heads = IntArrayDeque()
        private val queuedHeads = BooleanArray(numVertices)
        private var activeHead = -1
        var openHeads = 0
        var sweepPaused = false
        var retractedSinceSweep = false
        private val reached = IntArray(numVertices)
        private val queue = IntArrayList()
        private var stamp = 0

        fun queueHeads(vertices: IntArray) {
            for (v in vertices) {
                if (queuedHeads[v]) continue
                queuedHeads[v] = true
                heads.addLast(v)
            }
        }

        fun hasHead(): Boolean = activeHead >= 0 || heads.isNotEmpty()

        fun nextHead(): Int {
            if (activeHead < 0) activeHead = heads.removeFirst()
            return activeHead
        }

        fun finishHead(count: Int) {
            queuedHeads[activeHead] = false
            activeHead = -1
            openHeads += count
        }

        fun reach(v: Int): Boolean {
            if (reached[v] == stamp) return false
            reached[v] = stamp
            queue.add(v)
            return true
        }

        fun beginTraversal() {
            stamp++
            queue.clear()
        }

        fun wasReached(v: Int): Boolean = reached[v] == stamp

        fun traversalQueue(): IntArrayList = queue
    }

    private class UpperSync(state: PropagationState, count: Int) {
        val maxima = LongArray(count)
        val pending = IntArrayList()

        // A repair or hub refresh finishes as one graph update. Poll the wall token inside it and
        // debit every visit, so a logical work slice can resume at the next update.
        val visit: () -> Unit = {
            state.checkAtomicPropagationWork()
            state.work++
        }
        var used = false
        var activeCaps = 0
        var upperVersion = -1L
        var cursor = 0
        var asserting = false
        var addedSinceSweep = false

        fun restartIfChanged(state: PropagationState) {
            if (state.intUpperVersion == upperVersion) return
            upperVersion = state.intUpperVersion
            cursor = 0
            asserting = false
            pending.clear()
        }
    }

    init {
        // Numbered over every endpoint, including those only a domain edge mentions, so the vertex space
        // does not depend on which edges the graph ends up holding.
        val seen = IntHashSet()
        for (e in edges) {
            if (e.source != DifferenceFragment.ZERO) seen.add(e.source)
            if (e.target != DifferenceFragment.ZERO) seen.add(e.target)
        }
        nodes = seen.toIntArray().also { it.sort() }
        val zeroNode = nodes.size
        fun nodeOf(endpoint: Int) =
            if (endpoint == DifferenceFragment.ZERO) zeroNode else nodes.binarySearchInt(endpoint).coerceAtLeast(-1)
        numVertices = nodes.size + 1

        val paths = HashMap<Int, MutableList<ExtentPath>>()
        val spans = ArrayList<ExtentPath>()
        val dimensions = IntHashSet()
        val definitions = IntHashSet()
        for (link in extentLinks) {
            val from = nodeOf(link.finish)
            val to = nodeOf(link.origin)
            if (from < 0 || to < 0) continue
            val path = ExtentPath(to, from, link)
            paths.getOrPut(from) { ArrayList() }.add(path)
            spans.add(path)
            dimensions.add(link.dimension)
            definitions.add(link.definingFactor)
            if (link.offsetFactor >= 0) definitions.add(link.offsetFactor)
        }
        extentsByHead = paths
        upperSpans = spans
        initialIntEventWatches = capWatches(dimensions)
        premiseIntVars = if (paths.isEmpty()) intVars else dimensions.run {
            for (v in intVars) add(v)
            toIntArray().also { it.sort() }
        }
        premiseFactors = definitions.toIntArray().also { it.sort() }

        guards = IntArray(edges.size)
        tail = IntArray(edges.size + spans.size)
        head = IntArray(tail.size)
        bound = LongArray(tail.size)
        hub = BooleanArray(tail.size)
        edges.forEachIndexed { i, e ->
            guards[i] = e.guard
            tail[i] = nodeOf(e.source)
            head[i] = nodeOf(e.target)
            bound[i] = e.bound
            hub[i] = e.domainBound
        }
        for ((i, span) in spans.withIndex()) {
            val edge = guards.size + i
            tail[edge] = span.origin
            head[edge] = span.finish
        }

        val counts = IntArray(nodes.size + 2)
        var guarded = 0
        for (i in guards.indices) {
            if (guards[i] == DifferenceEdge.ALWAYS && i !in indexGuards) continue
            counts[head[i] + 1]++
            guarded++
        }
        for (v in 1 until counts.size) counts[v] += counts[v - 1]
        bucketStart = counts
        bucketEdge = IntArray(guarded)
        val fill = counts.copyOf()
        for (i in guards.indices) {
            if (guards[i] == DifferenceEdge.ALWAYS && i !in indexGuards) continue
            bucketEdge[fill[head[i]]++] = i
        }
        val vertices = IntArrayList()
        for (v in 0..nodes.size) {
            if (bucketStart[v] < bucketStart[v + 1] || v in extentsByHead) vertices.add(v)
        }
        bucketVertex = vertices.toIntArray()

        val revCounts = IntArray(numVertices + 1)
        for (i in tail.indices) revCounts[head[i] + 1]++
        for (v in 1 until revCounts.size) revCounts[v] += revCounts[v - 1]
        revStart = revCounts
        revEdge = IntArray(tail.size)
        val revFill = revCounts.copyOf()
        for (i in tail.indices) revEdge[revFill[head[i]]++] = i
    }

    private fun capWatches(dimensions: IntHashSet): IntArray? {
        if (dimensions.size == 0) return null
        val watched = dimensions.toIntArray()
        if (indexGuards.isEmpty()) return IntArray(watched.size) { IntEvent.pack(watched[it], IntEvent.UB_LOWERED) }
        // An index guard can also read a lower bound or an interior deletion on the same column.
        return IntArray(watched.size * IntEvent.COUNT) { i ->
            IntEvent.pack(watched[i / IntEvent.COUNT], i % IntEvent.COUNT)
        }
    }

    // Asserting `a → b` can only shorten a path `y ⇝ x` through it, which needs `y ⇝ a`, so only heads
    // reaching a newly asserted tail can gain a refutation.
    private fun headsToSweep(session: Session): IntArray {
        if (session.newTails.size == 0) return bucketVertex
        val graph = session.graph
        session.beginTraversal()
        for (i in 0 until session.newTails.size) session.reach(session.newTails[i])
        val queue = session.traversalQueue()
        val visit = session.graphVisit
        var read = 0
        while (read < queue.size) {
            val u = queue[read++]
            for (i in revStart[u] until revStart[u + 1]) {
                visit?.invoke()
                val e = revEdge[i]
                if (graph.isActive(e)) session.reach(tail[e])
            }
        }
        val out = IntArrayList()
        for (v in bucketVertex) {
            visit?.invoke()
            if (session.wasReached(v)) out.add(v)
        }
        return out.toIntArray()
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val session = (state.refPayload[factorId] as? Session)
            ?: Session(state, numVertices, tail, head, bound, hub, resolveGuards(state))
                .also { state.refPayload[factorId] = it }
        session.reason = null
        val graph = session.graph
        if (!graph.usable) return true
        // Retraction must complete before any assertion: an edge held by a branch the search has left
        // would otherwise contribute a path that the current state does not contain.
        retractReleasedEdges(state, session)
        prepareCaps(state, session)
        if (!assertHeldEdges(state, session)) return false
        if (!assertLiveCaps(state, session)) return false
        // Completed heads need no revisit on descent while their asserted paths and implied pins survive.
        val descended = state.numDecisions >= session.sweptDecisions
        val changed = session.assertVersion != session.sweptVersion
        if (!changed && descended && !session.retractedSinceSweep && !session.hasHead()) {
            session.newTails.clear()
            session.upper?.let { it.used = it.activeCaps != 0 }
            return true
        }
        // An extent cap can shorten a path between two wakes at the same decision.
        // Deferring a refutation never drops it: the edge stays open for the Boolean layer. Assertion and
        // retraction stay eager because a negative cycle must be seen on the trail that produced it.
        if (state.numDecisions == session.sweptDecisions && !session.retractedSinceSweep &&
            session.upper?.addedSinceSweep != true && !session.sweepPaused
        ) return true
        if (!session.sweepPaused || changed || session.retractedSinceSweep ||
            state.numDecisions != session.sweptDecisions
        ) {
            session.openHeads = 0
        }
        if (changed || !descended || session.retractedSinceSweep) {
            // A route through the constant can shorten outside row-only reachability, so it widens the
            // scheduled heads. Retraction can release implied guards even on a sibling at the same depth.
            val visit = session.graphVisit
            if (visit != null) state.checkFiniteWork()
            val hubMoved = graph.refreshZeroDistances(zeroVertex, visit)
            val heads = if (descended && !hubMoved && !session.retractedSinceSweep) {
                headsToSweep(session)
            } else {
                bucketVertex
            }
            if (visit != null) state.work += heads.size
            session.queueHeads(heads)
            session.newTails.clear()
            session.retractedSinceSweep = false
            session.upper?.addedSinceSweep = false
            session.sweptVersion = session.assertVersion
        }
        session.sweptDecisions = state.numDecisions
        return try {
            refuteOpenEdges(state, session).also {
                session.sweepPaused = !it
                if (!session.hasHead()) session.upper?.let { upper -> upper.used = upper.activeCaps != 0 }
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            session.sweepPaused = true
            throw interrupted
        }
    }

    private fun resolveGuards(state: PropagationState): IntArray {
        if (indexGuards.isEmpty()) return guards
        return guards.copyOf().also { resolved ->
            for ((edge, selector) in indexGuards) {
                resolved[edge] = Lit.make(state.atomVarEq(selector.variable, selector.value), true)
            }
        }
    }

    // The scans over every edge are separate methods so each compiles apart from the rest of the fixpoint step.
    private fun retractReleasedEdges(state: PropagationState, session: Session) {
        val graph = session.graph
        for (e in session.guards.indices) {
            if (!graph.isActive(e) || asserted(state, session, e)) continue
            graph.retract(e)
            session.retractedSinceSweep = true
        }
    }

    private fun assertHeldEdges(state: PropagationState, session: Session): Boolean {
        val graph = session.graph
        val visit = session.graphVisit
        var assertedOne = false
        for (e in session.guards.indices) {
            if (graph.isActive(e) || !asserted(state, session, e)) continue
            if (visit != null && assertedOne) state.checkFiniteWork()
            val cycle = graph.assertEdge(e, visit)
            assertedOne = true
            session.assertVersion++
            session.newTails.add(tail[e])
            if (cycle == null) continue
            recordCycle(state, session, cycle)
            return false
        }
        return true
    }

    private fun prepareCaps(state: PropagationState, session: Session) {
        val sync = session.upper ?: return
        sync.restartIfChanged(state)
        if (sync.asserting) return
        val room = IncrementalDifferenceGraph.weightRoom(numVertices)
        while (sync.cursor < upperSpans.size) {
            state.checkFiniteWork()
            val i = sync.cursor++
            val e = guards.size + i
            val link = upperSpans[i].link
            val maximum = state.intDomains[link.dimension].max
            if (session.graph.isActive(e)) {
                if (maximum == sync.maxima[i]) continue
                session.graph.retract(e)
                sync.activeCaps--
                session.retractedSinceSweep = true
            }
            if (maximum >= state.rootDomains[link.dimension].max) continue
            val cap = subExactOrNull(maximum, link.offset) ?: continue
            if (cap !in -room..room) continue
            sync.maxima[i] = maximum
            session.graphWeights[e] = cap
            sync.pending.add(e)
        }
        sync.asserting = true
        sync.cursor = 0
    }

    private fun assertLiveCaps(state: PropagationState, session: Session): Boolean {
        val sync = session.upper ?: return true
        while (sync.cursor < sync.pending.size) {
            state.checkFiniteWork()
            val e = sync.pending[sync.cursor]
            sync.used = true
            val cycle = session.graph.assertEdge(e, sync.visit)
            if (cycle != null) {
                recordCycle(state, session, cycle)
                return false
            }
            sync.cursor++
            sync.activeCaps++
            session.assertVersion++
            session.newTails.add(tail[e])
            sync.addedSinceSweep = true
        }
        return true
    }

    private fun asserted(state: PropagationState, session: Session, e: Int): Boolean =
        session.guards[e] == DifferenceEdge.ALWAYS || state.litTrue(session.guards[e])

    // Edge `x → y` of weight w closes a negative cycle exactly when the shortest asserted path `y ⇝ x` has
    // weight d with d + w < 0, so one search out of y decides every open edge with head y.
    private fun refuteOpenEdges(state: PropagationState, session: Session): Boolean {
        val capVisit = session.graphVisit
        val visits = if (capVisit != null) ExecutionControl {
            capVisit()
            false
        } else ExecutionControl {
            state.checkFiniteWork()
            false
        }
        while (session.hasHead() && session.openHeads < HEAD_SWEEP_BUDGET) {
            if (capVisit != null) state.checkFiniteWork()
            val v = session.nextHead()
            val count = refuteHead(state, session, v, visits)
            if (count == HUB_REFUTATION_FAILED) return false
            session.finishHead(count)
        }
        return true
    }

    private fun refuteHead(state: PropagationState, session: Session, v: Int, visits: ExecutionControl): Int {
        collectOpenEdges(state, session, v)
        val extents = if (state.incremental) emptyList() else extentsByHead[v].orEmpty()
        val count = if (session.pending.size == 0) 0 else 1
        if (count == 0 && extents.isEmpty()) return 0
        val open = refuteViaHub(state, session, v)
        if (open == HUB_REFUTATION_FAILED) return HUB_REFUTATION_FAILED
        collectExtents(state, session, v, extents, visits)
        if (open == 0 && session.pendingExtents.isEmpty()) return count
        val search = if (session.pendingExtents.isEmpty() && session.graphVisit == null) {
            ExecutionControl.Never
        } else visits
        if (!refuteBySearch(state, session, v, search) || !tightenExtents(state, session, visits)) {
            return HUB_REFUTATION_FAILED
        }
        return count
    }

    private fun collectExtents(
        state: PropagationState,
        session: Session,
        finish: Int,
        extents: List<ExtentPath>,
        visits: ExecutionControl,
    ) {
        session.pendingExtents.clear()
        if (extents.isEmpty()) return
        val graph = session.graph
        val atFinish = graph.potentialOf(finish)
        for (extent in extents) {
            visits()
            // Reduced path weights are nonnegative. The potential difference bounds how much a
            // path from finish to origin could raise the dimension minimum.
            val maximumFloor = addExactOrNull(extent.link.offset, atFinish)?.let {
                subExactOrNull(it, graph.potentialOf(extent.origin))
            }
            if (maximumFloor != null && maximumFloor <= state.intDomains[extent.link.dimension].min) continue
            session.pendingExtents.add(extent)
            session.pendingTails.add(extent.origin)
        }
    }

    // A path from finish to origin bounds origin - finish. Its guards and the exact linked
    // dimension equality yield a lower extent bound without fixing either endpoint.
    private fun tightenExtents(
        state: PropagationState,
        session: Session,
        visits: ExecutionControl,
    ): Boolean {
        val graph = session.graph
        for (extent in session.pendingExtents) {
            visits()
            val distance = graph.distanceTo(extent.origin)
            if (distance == NO_BOUND) continue
            val link = extent.link
            val lower = link.offset - distance
            if (((link.offset xor distance) and (link.offset xor lower)) < 0L) continue
            if (lower <= state.intDomains[link.dimension].min) continue
            val reason = blockingClause(state, session, graph.pathTo(extent.origin, visits), visits)
            if (state.tightenIntMin(link.dimension, lower, reason)) continue
            val dimensions = intArrayOf(link.dimension)
            val limits = collectLinearTightenAntecedents(
                state, dimensions, excludeIdx = -1, extraLit = 0,
            )
            val conflict = if (limits == null) reason else reason + limits
            val premises = IntArray(conflict.size) { i ->
                visits()
                Lit.variable(conflict[i])
            }
            session.reason = conflict
            state.conflictLevels = state.collectLevelsForVars(premises, dimensions)
            return false
        }
        return true
    }

    // A head's stages are separate methods so each JIT-compiles apart from the whole sweep.
    private fun collectOpenEdges(state: PropagationState, session: Session, v: Int) {
        val graph = session.graph
        val visit = session.graphVisit
        session.pending.clear()
        session.pendingTails.clear()
        for (i in bucketStart[v] until bucketStart[v + 1]) {
            visit?.invoke()
            val e = bucketEdge[i]
            if (graph.isActive(e) || state.litTruth(session.guards[e]) != null) continue
            session.pending.add(e)
            session.pendingTails.add(tail[e])
        }
    }

    // Refutes through the already-measured constant node without a search. Returns how many pending edges
    // remain open, or HUB_REFUTATION_FAILED when a refutation conflicts.
    private fun refuteViaHub(state: PropagationState, session: Session, v: Int): Int {
        val graph = session.graph
        val visit = session.graphVisit
        var open = 0
        for (k in 0 until session.pending.size) {
            visit?.invoke()
            val e = session.pending[k]
            if (state.litTruth(session.guards[e]) != null) continue
            if (closesNegativeCycle(hubDistance(graph, v, tail[e]), bound[e])) {
                val route = graph.pathToZeroFrom(v, visit) + graph.pathFromZeroTo(tail[e], visit)
                if (!refute(state, session, e, route)) return HUB_REFUTATION_FAILED
                continue
            }
            open++
        }
        return open
    }

    private fun refuteBySearch(state: PropagationState, session: Session, v: Int, visits: ExecutionControl): Boolean {
        val graph = session.graph
        val visit = session.graphVisit
        graph.shortestPathsFrom(v, session.pendingTails.toIntArray(), visits)
        for (k in 0 until session.pending.size) {
            visit?.invoke()
            val e = session.pending[k]
            if (state.litTruth(session.guards[e]) != null) continue // an earlier refutation in this sweep decided it
            val d = graph.distanceTo(tail[e])
            if (!closesNegativeCycle(d, bound[e])) continue
            val path = graph.pathTo(tail[e], visits)
            if (!refute(state, session, e, path, visits)) return false
        }
        return true
    }

    private fun refute(
        state: PropagationState,
        session: Session,
        e: Int,
        path: IntArray,
        visits: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        val antecedents = blockingClause(state, session, path, visits)
        val lit = Lit.negate(session.guards[e])
        if (state.pinLit(lit, antecedents)) return true
        recordConflict(state, session, path, antecedents + lit)
        return false
    }

    private fun recordCycle(state: PropagationState, session: Session, cycle: IntArray) {
        recordConflict(state, session, cycle, blockingClause(state, session, cycle))
    }

    private fun recordConflict(state: PropagationState, session: Session, path: IntArray, clause: IntArray) {
        session.reason = clause
        val visit = session.graphVisit ?: return
        val usesCap = path.any { edge ->
            visit()
            edge >= guards.size
        }
        if (!usesCap) return
        // A dimension's other endpoint can have a later level than the upper bound that closed this cycle.
        val variables = IntArray(clause.size) { i -> Lit.variable(clause[i]) }
        state.conflictLevels = state.collectLevelsForVars(variables, emptyIntArray())
    }

    // Negated guards of asserted edges, all currently false as conflict analysis requires. An
    // all-unconditional set yields the empty clause: the system is unsatisfiable outright.
    private fun blockingClause(
        state: PropagationState,
        session: Session,
        edges: IntArray,
        visits: ExecutionControl = ExecutionControl.Never,
    ): IntArray {
        val lits = IntArrayList(edges.size)
        val capVisit = session.graphVisit
        val seen = if (visits !== ExecutionControl.Never || capVisit != null) IntHashSet(edges.size) else null
        for (e in edges) {
            if (visits === ExecutionControl.Never) capVisit?.invoke() else visits()
            val g = if (e < guards.size) session.guards[e] else {
                val i = e - guards.size
                Lit.make(state.atomVarLe(upperSpans[i].link.dimension, checkNotNull(session.upper).maxima[i]), true)
            }
            if (g == DifferenceEdge.ALWAYS) continue
            val negated = Lit.negate(g)
            val fresh = seen?.add(negated) ?: !lits.contains(negated)
            if (fresh) lits.add(negated)
        }
        return if (lits.isEmpty()) emptyIntArray() else lits.toIntArray()
    }

    // NO_BOUND when either half is unreachable or the sum overflows; two ±2^62 clamps of an unbounded model
    // can sum past Long.
    private fun hubDistance(graph: IncrementalDifferenceGraph, from: Int, to: Int): Long {
        val a = graph.distanceToZeroFrom(from)
        val b = graph.distanceFromZeroTo(to)
        if (a == NO_BOUND || b == NO_BOUND) return NO_BOUND
        val sum = a + b
        return if (((a xor sum) and (b xor sum)) < 0L) NO_BOUND else sum
    }

    // An unreachable distance or an overflowing sum decides nothing.
    private fun closesNegativeCycle(distance: Long, weight: Long): Boolean {
        if (distance == NO_BOUND) return false
        val sum = distance + weight
        if (((distance xor sum) and (weight xor sum)) < 0L) return false
        return sum < 0L
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (state.refPayload[factorId] as? Session)?.reason

    private companion object {
        // Deliberately equal to IncrementalDifferenceGraph.UNREACHABLE: both mean no path of any weight.
        const val NO_BOUND: Long = Long.MAX_VALUE
    }
}
