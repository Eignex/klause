package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.CrossFactorPropagator
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevLong
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.collectLevelsForVars
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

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
    separationSources: List<DifferenceDiffnSource> = emptyList(),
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
    private class ExtentPath(val origin: Int, val link: DifferenceExtentLink)
    private val extentsByHead: Map<Int, List<ExtentPath>>
    private val diffnOrders: DifferenceDiffnOrders

    override val premiseIntVars: IntArray
    override val premiseFactors: IntArray
    override val initialIntEventWatches: IntArray?

    // Reverse index over every edge, narrowing a sweep to the heads an assertion could have moved.
    private val revStart: IntArray
    private val revEdge: IntArray
    private val booleanGuards: BooleanGuardIndex?

    private class BooleanGuardIndex(guards: IntArray) {
        val edges = MutableIntObjectMap<IntArrayList>()
        var count = 0
            private set
        var lastVariable = -1
            private set

        init {
            for (e in guards.indices) {
                val guard = guards[e]
                if (guard == DifferenceEdge.ALWAYS) continue
                edges.getOrPut(guard) { IntArrayList(1) }.add(e)
                count++
                lastVariable = maxOf(lastVariable, Lit.variable(guard))
            }
        }
    }

    private class GuardPins(state: PropagationState, val index: BooleanGuardIndex) {
        val cursor = RevInt(state, 0)
        var scannedUntil = 0
        var initialized = false
        var recheck = false
        val active = IntArrayDeque()
        val pending = IntArray(index.count)
    }

    private class LinkedOrders(state: PropagationState) {
        val trail = RevLong(state, 0L)
        var serial = 0L
        var forced = mutableListOf<DifferenceDiffnOrders.ForcedOrder>()
        var sweep: DifferenceDiffnOrders.Sweep? = null
        var version = -1
        var depth = -1
        var discoveredVersion = -1
        var discoveredDepth = -1
        var positiveDimensions = 0
        var needsRescan = true
        val cycleSnapshot = DifferenceDiffnOrderCycles.Snapshot()

        fun restart() {
            sweep = null
            needsRescan = true
        }
    }

    // A potential feasible for a set stays feasible for any subset, so only the pin cursor needs a trail.
    private class Session(
        numVertices: Int,
        tail: IntArray,
        head: IntArray,
        bound: LongArray,
        hub: BooleanArray,
        val guards: IntArray,
        var pins: GuardPins?,
        private val linkedSweepTrail: RevLong?,
        val orders: LinkedOrders?,
    ) {
        val graph = IncrementalDifferenceGraph(numVertices, tail, head, bound, hub)
        val pending = IntArrayList()
        val pendingTails = IntArrayList()
        var reason: IntArray? = null

        // Bumped only when an edge is asserted, the one way a path can shorten.
        var assertVersion: Int = 0
        var sweptVersion: Int = -1
        var sweptDecisions: Int = -1

        private var linkedSweepSerial = 0L
        val linkedSweepRolledBack: Boolean get() = linkedSweepTrail?.let { it.value != linkedSweepSerial } ?: false

        fun recordLinkedSweep() {
            val trail = linkedSweepTrail ?: return
            trail.set(++linkedSweepSerial)
        }

        // Tails of the edges asserted since the last sweep.
        val newTails = IntArrayList()

        val heads = IntArrayDeque()
        private val queuedHeads = BooleanArray(numVertices)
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

        fun nextHead(): Int = heads.removeFirst().also { queuedHeads[it] = false }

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
        val dimensions = IntHashSet()
        val definitions = IntHashSet()
        for (link in extentLinks) {
            val from = nodeOf(link.finish)
            val to = nodeOf(link.origin)
            if (from < 0 || to < 0) continue
            paths.getOrPut(from) { ArrayList() }.add(ExtentPath(to, link))
            dimensions.add(link.dimension)
            definitions.add(link.definingFactor)
            if (link.offsetFactor >= 0) definitions.add(link.offsetFactor)
        }
        extentsByHead = paths
        diffnOrders = DifferenceDiffnOrders(separationSources, ::nodeOf)
        for (variable in diffnOrders.variables) dimensions.add(variable)
        val extraWatches = diffnOrders.variables.filter { it !in intVars }.toIntArray()
        initialIntEventWatches = if (extraWatches.isEmpty()) null else IntEvent.boundEventWatches(extraWatches)
        for (factor in diffnOrders.premises) definitions.add(factor)
        premiseIntVars = if (dimensions.size == 0) intVars else dimensions.run {
            for (v in intVars) add(v)
            toIntArray().also { it.sort() }
        }
        premiseFactors = definitions.toIntArray().also { it.sort() }

        guards = IntArray(edges.size)
        tail = IntArray(edges.size)
        head = IntArray(edges.size)
        bound = LongArray(edges.size)
        hub = BooleanArray(edges.size)
        edges.forEachIndexed { i, e ->
            guards[i] = e.guard
            tail[i] = nodeOf(e.source)
            head[i] = nodeOf(e.target)
            bound[i] = e.bound
            hub[i] = e.domainBound
        }
        booleanGuards = if (indexGuards.isEmpty()) BooleanGuardIndex(guards) else null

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
        for (i in guards.indices) revCounts[head[i] + 1]++
        for (v in 1 until revCounts.size) revCounts[v] += revCounts[v - 1]
        revStart = revCounts
        revEdge = IntArray(guards.size)
        val revFill = revCounts.copyOf()
        for (i in guards.indices) revEdge[revFill[head[i]]++] = i
    }

    // Asserting `a → b` can only shorten a path `y ⇝ x` through it, which needs `y ⇝ a`, so only heads
    // reaching a newly asserted tail can gain a refutation.
    private fun headsToSweep(session: Session): IntArray {
        if (session.newTails.size == 0) return bucketVertex
        val graph = session.graph
        session.beginTraversal()
        for (i in 0 until session.newTails.size) session.reach(session.newTails[i])
        val queue = session.traversalQueue()
        var read = 0
        while (read < queue.size) {
            val u = queue[read++]
            for (i in revStart[u] until revStart[u + 1]) {
                val e = revEdge[i]
                if (graph.isActive(e)) session.reach(tail[e])
            }
        }
        val out = IntArrayList()
        for (v in bucketVertex) if (session.wasReached(v)) out.add(v)
        return out.toIntArray()
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val session = (state.refPayload[factorId] as? Session) ?: run {
            val pins = booleanGuards?.takeIf { it.lastVariable < state.problem.numBoolVars }
                ?.let { GuardPins(state, it) }
            val linkedSweepTrail = if (extentsByHead.isEmpty() || state.incremental) null else RevLong(state, 0L)
            val orders = if (!diffnOrders.enabled || state.incremental) null else LinkedOrders(state)
            Session(numVertices, tail, head, bound, hub, resolveGuards(state), pins, linkedSweepTrail, orders)
                .also { state.refPayload[factorId] = it }
        }
        session.reason = null
        val graph = session.graph
        if (!graph.usable) return true
        if (!syncGuardEdges(state, session)) return false
        if (!propagateGraph(state, session)) return false
        return propagateOrders(state, session)
    }

    private fun propagateGraph(state: PropagationState, session: Session): Boolean {
        val graph = session.graph
        // A guard can return in the same pin slot while the bounds from its earlier sweep remain undone.
        val replayHeads = session.retractedSinceSweep || session.linkedSweepRolledBack
        // Completed heads need no revisit on descent while their asserted paths and implied pins survive.
        val descended = state.numDecisions >= session.sweptDecisions
        val changed = session.assertVersion != session.sweptVersion
        if (!changed && descended && !replayHeads && session.heads.isEmpty()) {
            session.newTails.clear()
            return true
        }
        // At most one sweep per decision, since the fixpoint wakes this propagator many times per node.
        // Deferring a refutation never drops it: the edge stays open for the Boolean layer. Assertion and
        // retraction stay eager because a negative cycle must be seen on the trail that produced it.
        if (state.numDecisions == session.sweptDecisions && !replayHeads) return true
        if (changed || !descended || replayHeads) {
            // A route through the constant can shorten outside row-only reachability, so it widens the
            // scheduled heads. Undo can release bounds and implied guards on a sibling at the same depth.
            val hubMoved = graph.refreshZeroDistances(zeroVertex)
            val heads = if (descended && !hubMoved && !replayHeads) {
                headsToSweep(session)
            } else {
                bucketVertex
            }
            session.queueHeads(heads)
            session.newTails.clear()
            session.retractedSinceSweep = false
            session.sweptVersion = session.assertVersion
        }
        session.sweptDecisions = state.numDecisions
        if (!session.heads.isEmpty()) session.recordLinkedSweep()
        return try {
            refuteOpenEdges(state, session)
        } catch (interrupted: FinitePropagationInterrupted) {
            // A charged query may stop after dequeuing a head. Reschedule from the surviving assertions.
            session.sweptVersion = -1
            session.sweptDecisions = -1
            throw interrupted
        }
    }

    private fun propagateOrders(state: PropagationState, session: Session): Boolean {
        val orders = session.orders ?: return true
        val version = session.assertVersion
        val depth = state.numDecisions
        // A suspended path refers to one graph and trail. A narrowed domain at that trail keeps its premises true.
        if (orders.trail.value != orders.serial || depth < orders.depth) orders.restart()
        if (orders.sweep != null && (orders.version != version || orders.depth != depth)) orders.restart()
        val sweep = orders.sweep ?: run {
            val rescan = orders.needsRescan || (orders.discoveredVersion != version && orders.discoveredDepth != depth)
            orders.version = version
            orders.depth = depth
            orders.trail.set(++orders.serial)
            diffnOrders.sweep(
                state, session.graph, session.guards, orders.forced, orders.positiveDimensions, rescan, version, orders.cycleSnapshot,
            ).also { orders.sweep = it }
        }
        sweep.advance(state)
        orders.sweep = null
        orders.needsRescan = false
        if (sweep.discovered) {
            orders.discoveredVersion = version
            orders.discoveredDepth = depth
            orders.positiveDimensions = sweep.positiveCount
            orders.forced = sweep.forced
        }
        val conflict = sweep.conflict ?: return true
        return failOrder(state, session, conflict)
    }

    private fun failOrder(state: PropagationState, session: Session, reason: IntArray): Boolean {
        session.reason = reason
        val vars = IntArray(reason.size) { Lit.variable(reason[it]) }
        state.conflictLevels = state.collectLevelsForVars(vars, premiseIntVars)
        return false
    }

    private fun syncGuardEdges(state: PropagationState, session: Session): Boolean {
        // Direct BoolView writes bypass the pin order, including reassignments of a trailed variable.
        if (state.hasDirectBoolWrites) session.pins = null
        val pins = session.pins
        if (pins == null) {
            retractReleasedEdges(state, session)
            return assertHeldEdges(state, session)
        }
        // A restored cursor identifies a changed prefix even when a sibling fills the same pin slots.
        // Remove released paths before considering any assertion under the new prefix.
        state.work += pins.active.size.toLong()
        if (pins.recheck || pins.cursor.value != pins.scannedUntil) reconcileActiveEdges(state, session, pins)
        val end = state.boolPinOrder.size
        val consistent = if (pins.initialized) {
            assertNewPins(state, session, pins, end)
        } else {
            assertHeldEdges(state, session)
        }
        pins.recheck = !consistent
        if (!consistent) return false
        pins.initialized = true
        pins.scannedUntil = end
        pins.cursor.set(end)
        return true
    }

    private fun reconcileActiveEdges(state: PropagationState, session: Session, pins: GuardPins) {
        repeat(pins.active.size) {
            val e = pins.active.removeFirst()
            val lit = session.guards[e]
            val v = Lit.variable(lit)
            if (state.boolAssignedAt(v) && state.boolValueAt(v) == Lit.isPositive(lit)) {
                pins.active.addLast(e)
            } else {
                session.graph.retract(e)
                session.retractedSinceSweep = true
                session.orders?.restart()
            }
        }
    }

    private fun assertNewPins(state: PropagationState, session: Session, pins: GuardPins, end: Int): Boolean {
        val inactive = pins.index.count - pins.active.size
        var size = 0
        for (i in pins.cursor.value until end) {
            val v = state.boolPinOrder[i]
            if (v >= state.problem.numBoolVars) continue
            val edges = pins.index.edges[Lit.make(v, state.boolValueAt(v))] ?: continue
            for (j in 0 until edges.size) {
                val e = edges[j]
                if (!session.graph.isActive(e)) pins.pending[size++] = e
            }
        }
        pins.pending.sort(0, size)
        for (i in 0 until size) {
            val e = pins.pending[i]
            if (assertEdge(session, e)) continue
            // Preserve guard visit charges, including the prefix reached by a failed assertion.
            state.work += i
            for (prior in 0..e) {
                if (session.guards[prior] != DifferenceEdge.ALWAYS && !session.graph.isActive(prior)) state.work++
            }
            return false
        }
        state.work += inactive
        return true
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
            session.orders?.restart()
        }
    }

    private fun assertHeldEdges(state: PropagationState, session: Session): Boolean {
        val graph = session.graph
        for (e in session.guards.indices) {
            if (graph.isActive(e) || !asserted(state, session, e)) continue
            if (!assertEdge(session, e)) return false
        }
        return true
    }

    private fun assertEdge(session: Session, edge: Int): Boolean {
        val cycle = session.graph.assertEdge(edge)
        session.assertVersion++
        session.newTails.add(tail[edge])
        if (cycle != null) {
            session.reason = blockingClause(session, cycle)
            return false
        }
        if (session.guards[edge] != DifferenceEdge.ALWAYS) session.pins?.active?.addLast(edge)
        return true
    }

    private fun asserted(state: PropagationState, session: Session, e: Int): Boolean =
        session.guards[e] == DifferenceEdge.ALWAYS || state.litTrue(session.guards[e])

    // Edge `x → y` of weight w closes a negative cycle exactly when the shortest asserted path `y ⇝ x` has
    // weight d with d + w < 0, so one search out of y decides every open edge with head y.
    private fun refuteOpenEdges(state: PropagationState, session: Session): Boolean {
        var openHeads = 0
        while (!session.heads.isEmpty() && openHeads < HEAD_SWEEP_BUDGET) {
            val v = session.nextHead()
            collectOpenEdges(state, session, v)
            val extents = if (state.incremental) emptyList() else extentsByHead[v].orEmpty()
            if (session.pending.size == 0 && extents.isEmpty()) continue
            if (session.pending.size > 0) openHeads++
            val open = refuteViaHub(state, session, v)
            if (open == HUB_REFUTATION_FAILED) return false
            if (open == 0 && extents.isEmpty()) continue
            for (extent in extents) {
                state.checkFiniteWork()
                session.pendingTails.add(extent.origin)
            }
            val visits = if (extents.isEmpty()) ExecutionControl.Never else ExecutionControl {
                state.checkFiniteWork()
                false
            }
            if (!refuteBySearch(state, session, v, visits)) return false
            if (!tightenExtents(state, session, extents, visits)) return false
        }
        return true
    }

    // A path from finish to origin bounds origin - finish. Its guards and the exact linked
    // dimension equality yield a lower extent bound without fixing either endpoint.
    private fun tightenExtents(
        state: PropagationState,
        session: Session,
        extents: List<ExtentPath>,
        visits: ExecutionControl,
    ): Boolean {
        val graph = session.graph
        for (extent in extents) {
            state.checkFiniteWork()
            val distance = graph.distanceTo(extent.origin)
            if (distance == NO_BOUND) continue
            val link = extent.link
            val lower = link.offset - distance
            if (((link.offset xor distance) and (link.offset xor lower)) < 0L) continue
            if (lower <= state.intDomains[link.dimension].min) continue
            val reason = blockingClause(session, graph.pathTo(extent.origin, visits), visits)
            if (state.tightenIntMin(link.dimension, lower, reason)) continue
            val dimensions = intArrayOf(link.dimension)
            val limits = collectLinearTightenAntecedents(
                state, dimensions, excludeIdx = -1, extraLit = 0,
            )
            val conflict = if (limits == null) reason else reason + limits
            val premises = IntArray(conflict.size) { i ->
                state.checkFiniteWork()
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
        session.pending.clear()
        session.pendingTails.clear()
        for (i in bucketStart[v] until bucketStart[v + 1]) {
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
        var open = 0
        for (k in 0 until session.pending.size) {
            val e = session.pending[k]
            if (state.litTruth(session.guards[e]) != null) continue
            if (closesNegativeCycle(hubDistance(graph, v, tail[e]), bound[e])) {
                val route = graph.pathToZeroFrom(v) + graph.pathFromZeroTo(tail[e])
                if (!refute(state, session, e, blockingClause(session, route))) return HUB_REFUTATION_FAILED
                continue
            }
            open++
        }
        return open
    }

    private fun refuteBySearch(state: PropagationState, session: Session, v: Int, visits: ExecutionControl): Boolean {
        val graph = session.graph
        graph.shortestPathsFrom(v, session.pendingTails.toIntArray(), visits)
        for (k in 0 until session.pending.size) {
            val e = session.pending[k]
            if (state.litTruth(session.guards[e]) != null) continue // an earlier refutation in this sweep decided it
            val d = graph.distanceTo(tail[e])
            if (!closesNegativeCycle(d, bound[e])) continue
            val path = graph.pathTo(tail[e], visits)
            if (!refute(state, session, e, blockingClause(session, path, visits))) return false
        }
        return true
    }

    private fun refute(state: PropagationState, session: Session, e: Int, antecedents: IntArray): Boolean {
        val lit = Lit.negate(session.guards[e])
        if (state.pinLit(lit, antecedents)) return true
        session.reason = antecedents + lit
        return false
    }

    // Negated guards of asserted edges, all currently false as conflict analysis requires. An
    // all-unconditional set yields the empty clause: the system is unsatisfiable outright.
    private fun blockingClause(
        session: Session,
        edges: IntArray,
        visits: ExecutionControl = ExecutionControl.Never,
    ): IntArray {
        val lits = IntArrayList(edges.size)
        val seen = if (visits === ExecutionControl.Never) null else IntHashSet(edges.size)
        for (e in edges) {
            if (seen != null) visits()
            val g = session.guards[e]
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
