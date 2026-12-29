package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.circuit.internals.CpGate
import com.eignex.klause.factor.circuit.internals.cpGateShouldSkip
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_MATCHING_NODES
import com.eignex.klause.factor.global.internals.ReginReachability
import com.eignex.klause.factor.global.internals.ValueIds
import com.eignex.klause.factor.global.internals.hallReason
import com.eignex.klause.factor.global.internals.reginMaximumMatching
import com.eignex.klause.factor.global.internals.reginTarjanScc
import com.eignex.klause.factor.global.internals.retainMatchingRows
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.RevLong
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet

internal class NValuePropagator(
    val intVars: IntArray,
    private val n: Int,
    private val xs: IntArray,
    private val mode: NValue.Mode,
    private val presents: IntArray,
    private val exceptValues: Set<Long>,
) : InterruptiblePropagator {

    private class NValueGate(state: PropagationState) : CpGate() {
        var scratch: MatchingScratch? = null
        private val ticket = RevLong(state, 0)
        private var generation = 0L
        private var kernel: Iterator<Boolean?>? = null

        fun resume(): Iterator<Boolean?>? {
            if (ticket.value != generation) kernel = null
            return kernel
        }

        fun advance(steps: Iterator<Boolean?>): Boolean {
            val result = steps.next()
            if (result == null) {
                // Undo must invalidate the cursor without keeping the sort buffers on the trail.
                if (kernel == null) ticket.set(++generation)
                kernel = steps
                started = false
                throw FinitePropagationInterrupted()
            }
            kernel = null
            started = true
            return result
        }
    }

    private class MatchingScratch(n: Int) {
        var rows: Array<IntArray>? = null
        val varToVal = IntArray(n)
        val distance = IntArray(n)
        val queue = IntArray(n)
        val iter = IntArray(n)
    }

    override fun interrupted(state: PropagationState, factorId: Int) {
        state.propagatorFailures.remove(this)
        (state.refPayload[factorId] as? CpGate)?.started = false
    }

    override val initialIntEventWatches: IntArray? =
        if (presents.isEmpty()) IntEvent.allEventWatches(intVars) else null

    override val consumesIntEventDelta: Boolean = presents.isEmpty()

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this] ?: OptionalPresence.withPresencePremises(
            presents,
            state,
            collectHoleAndBoundAntecedents(state, intVars),
        )

    private fun bound(state: PropagationState, v: Int, lower: Boolean, need: Long): Int =
        state.boundLiteral(v, lower, need, state.undo.size, state.currentLevel)

    // Fail with `ant` plus `v`'s own domain, the bound a tightening of `v` ran into.
    private fun failOn(state: PropagationState, ant: IntArray?, v: Int): Boolean {
        state.propagatorFailures[this] = ReasonLiterals().apply {
            addAll(ant)
            addAll(collectHoleAndBoundAntecedents(state, intArrayOf(v)))
        }.literals()
        return false
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        // Optional or excepted positions need not contribute a value, so mandatory matching and
        // kernel filtering cannot count every position as a required representative.
        if (presents.isNotEmpty() || exceptValues.isNotEmpty()) return propagateGreedy(state)

        val gate = (state.refPayload[factorId] as? NValueGate) ?: NValueGate(state).also {
            state.refPayload[factorId] = it
        }
        gate.resume()?.let { steps ->
            val feasible = gate.advance(steps)
            // A wake during a paused pass can narrow a position already scanned, or require fresh matching.
            if (feasible && state.hasIntEventDirtyVars(factorId)) state.propEnq(factorId)
            return feasible
        }
        if (state.cpGateShouldSkip(factorId)) return true

        // atLeast / eq: the distinct count is at most a maximum var↦value matching (Bessière, Hebrard, Hnich,
        // Kiziltan, Walsh, "Filtering Algorithms for the NValue Constraint", Constraints 11(4), 2006,
        // https://doi.org/10.1007/s10601-006-9001-9). A count pinned to that maximum makes the matching mandatory.
        if (mode != NValue.Mode.AtMost) {
            // The matching enumerates domains; a domain too large to walk falls back to `n ≤ |xs|`.
            if (xs.all { state.intDomains[it].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null }) {
                val matching = buildMatching(state, gate)
                if (!propagateMatching(state, matching)) return false
                // At the matching maximum every assignment already satisfies the upper bound.
                // Matching has filtered the lower bound, so the windows cannot prune further.
                if (state.intDomains[n].min == matching.size.toLong()) return true
            } else if (xs.size < state.intDomains[n].max && !state.tightenIntMax(n, xs.size.toLong(), IntArray(0))) {
                return failOn(state, IntArray(0), n)
            }
        }
        // atMost / eq: bound consistency over kernels of disjoint value windows.
        return mode == NValue.Mode.AtLeast || gate.advance(iterator { yield(kernelBoundConsistency(state)) })
    }

    private fun propagateMatching(state: PropagationState, matching: Matching): Boolean {
        val count = state.intDomains[n]
        val maximum = matching.size.toLong()
        if (count.max <= maximum && count.min < maximum) return true

        // Alternating paths from unmatched variables reach a Hall set that certifies the upper bound.
        val cover = if (state.currentLevel == 0) null else hallReason(state, coverVars(matching), emptyIntArray())
        if (count.max > maximum && !state.tightenIntMax(n, maximum, cover)) return failOn(state, cover, n)
        return state.intDomains[n].min != maximum || atLeastGacPrune(state, matching, cover)
    }

    // The final BFS reaches the Hall set from all unmatched variables. Keep the original variable order.
    private fun coverVars(m: Matching): IntArray {
        val cover = IntArrayList()
        for (i in xs.indices) {
            if (m.distance[i] != Int.MAX_VALUE) cover.add(xs[i])
        }
        return cover.toIntArray()
    }

    private fun propagateGreedy(state: PropagationState): Boolean {
        // The scans below enumerate domains. A domain too large to walk falls back to counting possibly-present
        // variables (upper) and definitely-present fixed non-excepted values (lower).
        val nonAbsent = xs.indices.filter { !OptionalPresence.isDefinitelyAbsent(presents, it, state) }
        if (nonAbsent.any { state.intDomains[xs[it]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null }) {
            val fixedValues = LongHashSet()
            for (i in xs.indices) {
                val domain = state.intDomains[xs[i]]
                if (OptionalPresence.isDefinitelyPresent(presents, i, state) &&
                    domain.min == domain.max && domain.min !in exceptValues
                ) {
                    fixedValues.add(domain.min)
                }
            }
            return tightenCount(state, fixedValues.size.toLong(), nonAbsent.size.toLong())
        }
        val unionValues = LongHashSet()
        for (i in xs.indices) {
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            state.intDomains[xs[i]].values.forEach { if (it !in exceptValues) unionValues.add(it) }
        }
        val maxDistinct = minOf(unionValues.size, nonAbsent.size)
        val present = IntArrayList(xs.size)
        for (i in xs.indices) if (OptionalPresence.isDefinitelyPresent(presents, i, state)) present.add(xs[i])
        present.sortByIntKey { state.intDomains[it].values.size }
        val covered = LongHashSet()
        var minDistinct = 0
        for (idx in 0 until present.size) {
            val d = state.intDomains[present[idx]]
            var disjoint = true
            d.values.forEach { if (it in exceptValues || covered.contains(it)) disjoint = false }
            if (disjoint) {
                minDistinct++
                d.values.forEach { covered.add(it) }
            }
        }
        return tightenCount(state, minDistinct.toLong(), maxDistinct.toLong())
    }

    private fun tightenCount(state: PropagationState, minDistinct: Long, maxDistinct: Long): Boolean {
        val nDom = state.intDomains[n]
        val tightenMin = mode != NValue.Mode.AtLeast && minDistinct > nDom.min
        val tightenMax = mode != NValue.Mode.AtMost && maxDistinct < nDom.max
        if (!tightenMin && !tightenMax) return true
        val ant = OptionalPresence.withPresencePremises(presents, state, collectHoleAndBoundAntecedents(state, xs))
        if (tightenMin && !state.tightenIntMin(n, minDistinct, ant)) return false
        return !tightenMax || state.tightenIntMax(n, maxDistinct, ant)
    }

    private class Matching(
        val varToVal: IntArray,
        val valToVar: IntArray,
        val values: LongArray,
        val adj: Array<IntArray>,
        val size: Int,
        val distance: IntArray,
    )

    private fun buildMatching(state: PropagationState, gate: NValueGate): Matching {
        val scratch = gate.scratch ?: MatchingScratch(xs.size).also {
            if (xs.size <= REGIN_RETAINED_MATCHING_NODES) gate.scratch = it
        }
        val ids = ValueIds()
        val varToVal = scratch.varToVal
        val holders = IntArrayList()
        // Value ids depend on enumeration order. Refill every row and retain only a complete, bounded graph.
        val adj = scratch.rows ?: Array(xs.size) { emptyIntArray() }
        scratch.rows = null
        for (i in xs.indices) {
            state.checkFiniteWork()
            varToVal[i] = -1
            val domain = state.intDomains[xs[i]].values
            val row = if (adj[i].size == domain.size) adj[i] else IntArray(domain.size).also { adj[i] = it }
            var filled = 0
            domain.forEachValue { v ->
                state.checkFiniteWork()
                val id = ids.idFor(v)
                if (id == holders.size) holders.add(-1)
                // With an empty seed every variable is in layer zero, so the first phase takes only free values.
                if (varToVal[i] == -1 && holders[id] == -1) {
                    varToVal[i] = id
                    holders[id] = i
                }
                row[filled++] = id
            }
        }
        if (retainMatchingRows(xs.size) { adj[it].size }) scratch.rows = adj
        val valToVar = holders.toIntArray()
        val matched = reginMaximumMatching(
            xs.size, adj, varToVal, valToVar, scratch.distance, scratch.queue, state, scratch.iter,
        )
        return Matching(varToVal, valToVar, ids.valueOfId.toLongArray(), adj, matched, scratch.distance)
    }

    // With a mandatory maximum matching, a pair in no maximum matching is removed and a matched pair crossing
    // strong components is forced. Matched edges run value→var, the rest var→value, and a source/sink joins
    // alternating paths from exposed vertices into one SCC.
    @Suppress("ReturnCount", "NestedBlockDepth")
    private fun atLeastGacPrune(state: PropagationState, m: Matching, ant: IntArray?): Boolean {
        val nv = xs.size
        val nVals = m.valToVar.size
        val total = nv + nVals + 2
        val src = nv + nVals
        val sink = nv + nVals + 1
        val adj = Array(total) { IntArrayList() }
        for (i in 0 until nv) {
            for (vId in m.adj[i]) {
                val vNode = nv + vId
                if (m.varToVal[i] == vId) adj[vNode].add(i) else adj[i].add(vNode)
            }
            if (m.varToVal[i] == -1) adj[src].add(i) else adj[i].add(src)
        }
        for (vId in 0 until nVals) {
            val vNode = nv + vId
            if (m.valToVar[vId] == -1) adj[vNode].add(sink) else adj[sink].add(vNode)
        }
        val scc = state.reginTarjanScc(adj, total)
        // Every maximum matching is used, as the count's lower bound demands as many values as one covers; an
        // edge left in no maximum matching stays out because nothing reachable from it leads back, which only
        // the domains of what it reaches can change.
        val bySource = HashMap<Int, IntArray?>()
        fun reasonFrom(node: Int): IntArray? = bySource.getOrPut(scc[node]) {
            if (state.currentLevel == 0) return@getOrPut null
            ReasonLiterals().apply {
                addAll(ant)
                add(bound(state, n, true, m.size.toLong()))
                val reached = ReginReachability(nv, total).hall(node, adj)
                reached.sort()
                for (j in reached) addAll(collectHoleAndBoundAntecedents(state, intArrayOf(xs[j])))
            }.literals()
        }
        for (i in 0 until nv) {
            for (vId in m.adj[i]) {
                if (scc[i] == scc[nv + vId]) continue
                val value = m.values[vId]
                val why = reasonFrom(if (m.varToVal[i] == vId) i else nv + vId)
                if (m.varToVal[i] == vId) {
                    if (!state.setInt(xs[i], value, why)) return failOn(state, why, xs[i])
                } else {
                    if (!state.excludeIntValue(xs[i], value, why)) return failOn(state, why, xs[i])
                }
            }
        }
        return true
    }

    // Suspend inside the inline comparator so the sort keeps its merge cursors. A bound publication
    // interrupted during atom wakes is safe to retry after the queue completes the committed move.
    private suspend inline fun <T> SequenceScope<Boolean?>.funded(operation: () -> T): T {
        while (true) {
            try {
                return operation()
            } catch (_: FinitePropagationInterrupted) {
                yield(null)
            }
        }
    }

    // N. Beldiceanu, "Pruning for the minimum constraint family and for the number of distinct values
    // constraint family", CP 2001, https://doi.org/10.1007/3-540-45578-7_15. A kernel is a maximal set of
    // pairwise-disjoint `[lb, ub]` windows; its size lower-bounds the count, and when it equals `n.max` each
    // variable is squeezed into its group's window. Bounds-only, so interior holes are ignored.
    private suspend fun SequenceScope<Boolean?>.kernelBoundConsistency(state: PropagationState): Boolean {
        val nv = xs.size
        val minVal = LongArray(nv)
        val maxVal = LongArray(nv)
        val indices = IntArray(nv)
        val scratch = IntArray(nv)
        var loop = true
        while (loop) {
            loop = false
            for (i in 0 until nv) {
                funded { state.checkFiniteWork() }
                minVal[i] = state.intDomains[xs[i]].min
                maxVal[i] = state.intDomains[xs[i]].max
            }
            val rLb = kernelPass(state, nv, minVal, maxVal, indices, scratch, lowerPass = true)
            if (rLb < 0) return false
            if (rLb > 0) loop = true
            val rUb = kernelPass(state, nv, minVal, maxVal, indices, scratch, lowerPass = false)
            if (rUb < 0) return false
            if (rUb > 0) loop = true
        }
        return true
    }

    // Returns -1 on conflict, 1 if it narrowed a domain, 0 otherwise.
    @Suppress("LongParameterList", "ReturnCount")
    private suspend fun SequenceScope<Boolean?>.kernelPass(
        state: PropagationState,
        nv: Int,
        minVal: LongArray,
        maxVal: LongArray,
        indices: IntArray,
        scratch: IntArray,
        lowerPass: Boolean,
    ): Int {
        // Index tie-break keeps the grouping deterministic across fires. Bounds are compared directly
        // because negating Long.MIN_VALUE cannot reverse its order.
        val order = argsortBy(nv, indices, scratch) { a, b ->
            funded { state.checkFiniteWork() }
            val byBound = if (lowerPass) minVal[a].compareTo(minVal[b]) else maxVal[b].compareTo(maxVal[a])
            if (byBound != 0) byBound else b.compareTo(a)
        }
        val kerRep = BooleanArray(nv)
        // Per group: the member whose bound closes its window (its least upper bound in the lower pass), and
        // the window's far edge. These members' ranges are pairwise disjoint.
        val closer = IntArrayList()
        val edge = LongArrayList()
        var min = Long.MIN_VALUE
        var max = Long.MIN_VALUE
        var nbKer = 0
        for (idx in 0 until nv) {
            funded { state.checkFiniteWork() }
            val node = order[idx]
            if (idx == 0) {
                min = minVal[node]
                max = maxVal[node]
                nbKer++
                closer.add(node)
            } else if (overlaps(lowerPass, minVal[node], maxVal[node], min, max)) {
                min = maxOf(min, minVal[node])
                max = minOf(max, maxVal[node])
                val current = closer[closer.size - 1]
                val tighter = if (lowerPass) maxVal[node] < maxVal[current] else minVal[node] > minVal[current]
                if (tighter) closer[closer.size - 1] = node
            } else {
                edge.add(if (lowerPass) max else min)
                min = minVal[node]
                max = maxVal[node]
                kerRep[node] = true
                nbKer++
                closer.add(node)
            }
        }
        // The kernel: each group's closing member stays on its side of the edge between it and the next.
        val kernel = ReasonLiterals()
        val step = if (lowerPass) 1 else -1
        for (g in 0 until closer.size) {
            funded { state.checkFiniteWork() }
            val x = xs[closer[g]]
            if (g < edge.size) kernel.add(bound(state, x, !lowerPass, edge[g]))
            if (g > 0) kernel.add(bound(state, x, lowerPass, edge[g - 1] + step))
        }
        val kernelLits = kernel.literals()
        var status = 0
        if (state.intDomains[n].min < nbKer) {
            val ant = if (state.currentLevel == 0) null else kernelLits
            if (!funded { state.tightenIntMin(n, nbKer.toLong(), ant) }) {
                failOn(state, ant, n)
                return -1
            }
            status = 1
        }
        // As many groups as values allowed: no variable may leave its group's window.
        if (state.intDomains[n].max == nbKer.toLong()) {
            kernel.add(bound(state, n, false, nbKer.toLong()))
            val base = kernel.literals()
            val stamp = IntArrayList()
            var group = 0
            for (idx in 0 until nv) {
                funded { state.checkFiniteWork() }
                val node = order[idx]
                if (kerRep[node]) {
                    val frontier = if (lowerPass) minVal[node] else maxVal[node]
                    val s = squeeze(state, base, stamp, frontier, lowerPass, if (group > 0) edge[group - 1] else null)
                    if (s < 0) return -1
                    if (s > 0) status = 1
                    stamp.clear()
                    group++
                }
                stamp.add(node)
            }
            val lastFrontier = if (lowerPass) Long.MAX_VALUE else Long.MIN_VALUE
            val s = squeeze(state, base, stamp, lastFrontier, lowerPass, if (group > 0) edge[group - 1] else null)
            if (s < 0) return -1
            if (s > 0) status = 1
        }
        return status
    }

    private fun overlaps(lowerPass: Boolean, nodeMin: Long, nodeMax: Long, min: Long, max: Long): Boolean =
        if (lowerPass) nodeMin <= max else nodeMax >= min

    // A group member that cannot reach the next group's frontier is clamped to the group's tightest shared
    // bound. Returns -1 on conflict, 1 if it narrowed a domain, 0 otherwise.
    @Suppress("LongParameterList")
    private suspend fun SequenceScope<Boolean?>.squeeze(
        state: PropagationState,
        base: IntArray,
        stamp: IntArrayList,
        frontier: Long,
        lowerPass: Boolean,
        previousEdge: Long?,
    ): Int {
        var status = 0
        val step = if (lowerPass) 1 else -1

        fun precedes(a: Long, b: Long): Boolean = if (lowerPass) a < b else a > b

        // The bound the pass raises in the lower pass and lowers in the upper one, and the opposite bound.
        fun near(vid: Int): Long = if (lowerPass) state.intDomains[vid].min else state.intDomains[vid].max
        fun far(vid: Int): Long = if (lowerPass) state.intDomains[vid].max else state.intDomains[vid].min

        // A member that cannot reach the next window, nor the previous one, shares its group's value: with the
        // member that set the squeeze, both confined to the group the same way.
        fun confined(vid: Int, lits: ReasonLiterals) {
            lits.add(bound(state, vid, !lowerPass, frontier - step))
            if (previousEdge != null) lits.add(bound(state, vid, lowerPass, previousEdge + step))
        }
        var limit = if (lowerPass) Long.MIN_VALUE else Long.MAX_VALUE
        var setter = -1
        for (i in 0 until stamp.size) {
            funded { state.checkFiniteWork() }
            val vid = xs[stamp[i]]
            if (precedes(far(vid), frontier) && precedes(limit, near(vid))) {
                limit = near(vid)
                setter = vid
            }
        }
        if (setter < 0) return 0
        for (i in 0 until stamp.size) {
            funded { state.checkFiniteWork() }
            val vid = xs[stamp[i]]
            if (!precedes(far(vid), frontier) || !precedes(near(vid), limit)) continue
            val ant = if (state.currentLevel == 0) {
                null
            } else {
                val reason = ReasonLiterals()
                for (literal in base) {
                    funded { state.checkFiniteWork() }
                    reason.add(literal)
                }
                confined(vid, reason)
                confined(setter, reason)
                reason.add(bound(state, setter, lowerPass, limit))
                reason.literals()
            }
            val held = funded {
                if (lowerPass) state.tightenIntMin(vid, limit, ant) else state.tightenIntMax(vid, limit, ant)
            }
            if (!held) {
                failOn(state, ant, vid)
                return -1
            }
            status = 1
        }
        return status
    }
}
