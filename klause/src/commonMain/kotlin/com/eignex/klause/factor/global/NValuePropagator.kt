package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.circuit.internals.CpGate
import com.eignex.klause.factor.circuit.internals.cpGateShouldSkip
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_MATCHING_ENTRIES
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_MATCHING_NODES
import com.eignex.klause.factor.global.internals.ReginAugmentScratch
import com.eignex.klause.factor.global.internals.ReginReachability
import com.eignex.klause.factor.global.internals.hallReason
import com.eignex.klause.factor.global.internals.reginTarjanScc
import com.eignex.klause.factor.global.internals.reginTryAugment
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

internal class NValuePropagator(
    val intVars: IntArray,
    private val n: Int,
    private val xs: IntArray,
    private val mode: NValue.Mode,
    private val presents: IntArray,
    private val exceptValues: Set<Long>,
) : InterruptiblePropagator {

    private class NValueGate : CpGate() {
        var augmentScratch: ReginAugmentScratch? = null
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

        val gate = (state.refPayload[factorId] as? NValueGate) ?: NValueGate().also {
            state.refPayload[factorId] = it
        }
        if (state.cpGateShouldSkip(factorId)) return true

        // atLeast / eq: the distinct count is at most a maximum var↦value matching (Bessière, Hebrard, Hnich,
        // Kiziltan, Walsh, "Filtering Algorithms for the NValue Constraint", Constraints 11(4), 2006,
        // https://doi.org/10.1007/s10601-006-9001-9). A count pinned to that maximum makes the matching mandatory.
        if (mode != NValue.Mode.AtMost) {
            // The matching enumerates domains; a domain too large to walk falls back to `n ≤ |xs|`.
            if (xs.all { state.intDomains[it].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null }) {
                val matching = buildMatching(state, gate)
                // No matching is larger: the variables alternating paths reach from unmatched ones are
                // confined to the values they reach (König's cover), a Hall set.
                val cover = if (state.currentLevel == 0) {
                    null
                } else {
                    hallReason(state, kingCoverVars(state, matching), emptyIntArray())
                }
                if (matching.size < state.intDomains[n].max &&
                    !state.tightenIntMax(n, matching.size.toLong(), cover)
                ) {
                    return failOn(state, cover, n)
                }
                if (state.intDomains[n].min == matching.size.toLong()) {
                    if (!atLeastGacPrune(state, matching, cover)) return false
                }
            } else if (xs.size < state.intDomains[n].max && !state.tightenIntMax(n, xs.size.toLong(), IntArray(0))) {
                return failOn(state, IntArray(0), n)
            }
        }
        // atMost / eq: bound consistency over kernels of disjoint value windows.
        if (mode != NValue.Mode.AtLeast) {
            if (!kernelBoundConsistency(state)) return false
        }
        return true
    }

    // The variables reachable over alternating paths (unmatched edges var→value, matched value→var) from the
    // unmatched variables. A maximum matching has no augmenting path, so each search only marks what it reaches.
    private fun kingCoverVars(state: PropagationState, m: Matching): IntArray {
        val scratch = m.scratch
        val stamp = scratch.nextStamp()
        for (i in xs.indices) {
            if (m.varToVal[i] == -1) {
                reginTryAugment(i, m.adj, m.varToVal, m.valToVar, scratch, stamp, state)
            }
        }
        val cover = IntArrayList()
        for (i in xs.indices) {
            val matched = m.varToVal[i]
            if (matched == -1 || scratch.isVisited(matched)) cover.add(xs[i])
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
            val nDom = state.intDomains[n]
            val tightenMin = mode != NValue.Mode.AtLeast && fixedValues.size.toLong() > nDom.min
            val tightenMax = mode != NValue.Mode.AtMost && nonAbsent.size.toLong() < nDom.max
            if (!tightenMin && !tightenMax) return true
            val boundsAnt = OptionalPresence.withPresencePremises(
                presents, state, collectHoleAndBoundAntecedents(state, xs),
            )
            if (tightenMin && !state.tightenIntMin(n, fixedValues.size.toLong(), boundsAnt)) {
                return false
            }
            return !tightenMax || state.tightenIntMax(n, nonAbsent.size.toLong(), boundsAnt)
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
        val nDom = state.intDomains[n]
        val tightenMin = mode != NValue.Mode.AtLeast && minDistinct.toLong() > nDom.min
        val tightenMax = mode != NValue.Mode.AtMost && maxDistinct.toLong() < nDom.max
        if (!tightenMin && !tightenMax) return true
        val ant = OptionalPresence.withPresencePremises(presents, state, collectHoleAndBoundAntecedents(state, xs))
        if (tightenMin && !state.tightenIntMin(n, minDistinct.toLong(), ant)) return false
        if (tightenMax && !state.tightenIntMax(n, maxDistinct.toLong(), ant)) return false
        return true
    }

    private class Matching(
        val varToVal: IntArray,
        val valToVar: IntArray,
        val values: LongArray,
        val adj: Array<IntArray>,
        val size: Int,
        val scratch: ReginAugmentScratch,
    )

    private fun buildMatching(state: PropagationState, gate: NValueGate): Matching {
        val valueId = MutableLongIntMap()
        val values = LongArrayList()
        val adj = Array(xs.size) { i ->
            state.checkFiniteWork()
            val domain = state.intDomains[xs[i]].values
            val ids = IntArray(domain.size)
            var filled = 0
            domain.forEachValue { v ->
                state.checkFiniteWork()
                var id = valueId.getOrDefault(v, -1)
                if (id < 0) {
                    id = values.size
                    values.add(v)
                    valueId.put(v, id)
                }
                ids[filled++] = id
            }
            ids
        }
        val nVals = values.size
        val varToVal = IntArray(xs.size) { -1 }
        val valToVar = IntArray(nVals) { -1 }
        val scratch = if (xs.size <= REGIN_RETAINED_MATCHING_NODES && nVals <= REGIN_RETAINED_MATCHING_ENTRIES) {
            (gate.augmentScratch ?: ReginAugmentScratch(xs.size, nVals).also { gate.augmentScratch = it }).also {
                it.ensureCapacity(xs.size, nVals)
            }
        } else {
            ReginAugmentScratch(xs.size, nVals)
        }
        var matched = 0
        for (i in xs.indices) {
            state.checkFiniteWork()
            if (reginTryAugment(i, adj, varToVal, valToVar, scratch, scratch.nextStamp(), state)) matched++
        }
        return Matching(varToVal, valToVar, values.toLongArray(), adj, matched, scratch)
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

    // N. Beldiceanu, "Pruning for the minimum constraint family and for the number of distinct values
    // constraint family", CP 2001, https://doi.org/10.1007/3-540-45578-7_15. A kernel is a maximal set of
    // pairwise-disjoint `[lb, ub]` windows; its size lower-bounds the count, and when it equals `n.max` each
    // variable is squeezed into its group's window. Bounds-only, so interior holes are ignored.
    private fun kernelBoundConsistency(state: PropagationState): Boolean {
        val nv = xs.size
        val minVal = LongArray(nv)
        val maxVal = LongArray(nv)
        val indices = IntArray(nv)
        val scratch = IntArray(nv)
        var loop = true
        while (loop) {
            loop = false
            for (i in 0 until nv) {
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
    private fun kernelPass(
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
            val x = xs[closer[g]]
            if (g < edge.size) kernel.add(bound(state, x, !lowerPass, edge[g]))
            if (g > 0) kernel.add(bound(state, x, lowerPass, edge[g - 1] + step))
        }
        val kernelLits = kernel.literals()
        var status = 0
        if (state.intDomains[n].min < nbKer) {
            val ant = if (state.currentLevel == 0) null else kernelLits
            if (!state.tightenIntMin(n, nbKer.toLong(), ant)) return if (failOn(state, ant, n)) 0 else -1
            status = 1
        }
        // As many groups as values allowed: no variable may leave its group's window.
        if (state.intDomains[n].max == nbKer.toLong()) {
            val base = ReasonLiterals().apply {
                addAll(kernelLits)
                add(bound(state, n, false, nbKer.toLong()))
            }.literals()
            val stamp = IntArrayList()
            var group = 0
            for (idx in 0 until nv) {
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
    private fun squeeze(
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
            val vid = xs[stamp[i]]
            if (precedes(far(vid), frontier) && precedes(limit, near(vid))) {
                limit = near(vid)
                setter = vid
            }
        }
        if (setter < 0) return 0
        for (i in 0 until stamp.size) {
            val vid = xs[stamp[i]]
            if (!precedes(far(vid), frontier) || !precedes(near(vid), limit)) continue
            val ant = if (state.currentLevel == 0) {
                null
            } else {
                ReasonLiterals().apply {
                    addAll(base)
                    confined(vid, this)
                    confined(setter, this)
                    add(bound(state, setter, lowerPass, limit))
                }.literals()
            }
            val held =
                if (lowerPass) state.tightenIntMin(vid, limit, ant) else state.tightenIntMax(vid, limit, ant)
            if (!held) return if (failOn(state, ant, vid)) 0 else -1
            status = 1
        }
        return status
    }
}
