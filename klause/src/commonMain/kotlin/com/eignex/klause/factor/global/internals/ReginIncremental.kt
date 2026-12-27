package com.eignex.klause.factor.global.internals

import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

/*
 * Reversible matching GAC for plain alldifferent. ReginIncrementalState keeps the maximum
 * matching and canonical SCC labels on the undo trail; forward fires patch SCC components
 * touched by domain removals, and backtracking restores them in O(changes).
 *
 * Variable i is node i; value-id j is node n + j in the cache's grow-only value universe.
 * Each SCC is labelled by its minimum node id, avoiding reversible writes to unchanged components.
 */

// Same contract as reginFilter: null at the GAC fixpoint, else the Hall-violator variable ids.
internal fun reginIncremental(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    // Assign every live id before sizing the reversible matching, in variable and value order.
    val valuesPerVar = cache.valuesPerVar(state, vars)
    val inc = cache.incrementalForKnownValues(state, vars)
    if (inc.valid.value == 0) return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror)
    return reginDelta(state, cache, inc, valuesPerVar, premises, mirror)
}

// On the first fire and after a backtrack or domain widening that invalidated the incremental state.
private fun reginRebuild(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val vars = inc.vars
    val n = inc.n
    val cap = inc.valueCap

    val present = BooleanArray(cap)
    var distinct = 0
    for (i in 0 until n) {
        for (j in valuesPerVar[i]) {
            if (!present[j]) {
                present[j] = true
                distinct++
            }
        }
    }
    if (distinct < n) return vars.copyOf()

    val matchingConflict = rebuildReginMatching(state, vars, cache, inc, valuesPerVar, n, cap)
    if (matchingConflict != null) return matchingConflict

    val conflict = reginSccReachPrune(state, vars, cache, inc, valuesPerVar, null, premises, mirror)
    if (conflict != null) return conflict
    inc.valid.set(1)
    for (i in 0 until n) inc.domRef[i].set(state.intDomains[vars[i]])
    cache.recordFixpoint(state, vars)
    return null
}

@Suppress("LongParameterList")
private fun rebuildReginMatching(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    n: Int,
    cap: Int,
): IntArray? {
    val matchVar = IntArray(n) { -1 }
    val matchVal = IntArray(cap) { -1 }
    for (i in 0 until n) {
        val j = inc.matchVar[i]
        if (j in 0 until cap && matchVal[j] == -1 && cache.valueOfId[j] in state.intDomains[vars[i]]) {
            matchVar[i] = j
            matchVal[j] = i
        }
    }
    // One Hopcroft-Karp pass (O(|E|·√n)) instead of per-variable augmenting searches, which dominate a cold
    // build at the root bake. On a non-perfect matching, one augmenting search from a free variable recovers
    // the Hall violator in its visited set.
    if (!reginHopcroftKarp(n, valuesPerVar, matchVar, matchVal, IntArray(n), IntArray(n))) {
        val visited = BooleanArray(cap)
        for (i in 0 until n) {
            if (matchVar[i] != -1) continue
            reginTryAugment(i, valuesPerVar, matchVar, matchVal, visited)
            val hall = IntArrayList()
            hall.add(vars[i])
            for (j in 0 until cap) if (visited[j] && matchVal[j] >= 0) hall.add(vars[matchVal[j]])
            return hall.toIntArray()
        }
    }
    for (i in 0 until n) inc.matchVar[i] = matchVar[i]
    for (j in 0 until cap) inc.matchVal[j] = matchVal[j]
    return null
}

// Patches SCC components touched by deleted edges, repairing broken matched edges along shortest
// augmenting paths when possible and rebuilding only when a domain widened or state is uninitialized.
private fun reginDelta(
    state: PropagationState,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val vars = inc.vars
    val n = inc.n
    val scratch = state.dirtyScratch(inc.total)
    // Only deleting an intra-component edge can split an SCC; cross-component edges carry no cycle.
    val dirtyLabels = scratch?.dirtyLabels?.also { it.clear() } ?: IntHashSet()
    val exposedVars = scratch?.exposedVars?.also { it.clear() } ?: IntArrayList()
    for (i in 0 until n) {
        val prev = inc.domRef[i].value ?: return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror)
        val cur = state.intDomains[vars[i]]
        if (cur === prev) continue
        cur.values.forEachValue { v ->
            if (v !in prev) return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror)
        }
        val matchedId = inc.matchVar[i]
        if (matchedId < 0) return reginRebuild(state, cache, inc, valuesPerVar, premises, mirror)
        prev.values.forEachValue { v ->
            if (v !in cur) {
                val vid = cache.idFor(v)
                if (vid == matchedId) exposedVars.add(i)
                if (inc.sccId[i] == inc.sccId[n + vid]) {
                    dirtyLabels.add(inc.sccId[i])
                }
            }
        }
    }
    var crossScc = false
    if (exposedVars.size > 0) {
        val repair = repairBrokenMatches(inc, valuesPerVar, exposedVars, dirtyLabels, scratch)
        if (repair.hallConflict != null) return repair.hallConflict
        crossScc = repair.crossScc
    }
    val effectiveDirty = if (crossScc) null else dirtyLabels
    val conflict = reginSccReachPrune(state, vars, cache, inc, valuesPerVar, effectiveDirty, premises, mirror)
    if (conflict != null) return conflict
    for (i in 0 until n) inc.domRef[i].set(state.intDomains[vars[i]])
    cache.recordFixpoint(state, vars)
    return null
}

private class MatchingRepairOutcome(val hallConflict: IntArray?, val crossScc: Boolean)

private val REPAIR_LOCAL = MatchingRepairOutcome(null, false)
private val REPAIR_CROSS = MatchingRepairOutcome(null, true)

private fun repairBrokenMatches(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    exposedVars: IntArrayList,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome = if (exposedVars.size == 1) {
    repairSingleBrokenMatch(inc, valuesPerVar, exposedVars[0], dirtyLabels, scratch)
} else {
    repairMultipleBrokenMatches(inc, valuesPerVar, exposedVars, dirtyLabels, scratch)
}

// Repairs a single exposed variable with a shortest augmenting path directly against `inc`,
// preferring a path inside its prior SCC so unrelated components keep their labels.
private fun repairSingleBrokenMatch(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    u0: Int,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome {
    val n = inc.n
    val cap = inc.valueCap
    val oldVid = inc.matchVar[u0]
    val queue = scratch?.bfsQueue ?: IntArray(n)
    val parent = scratch?.parentVar ?: IntArray(n)
    val visited = scratch?.visitedStamp ?: IntArray(cap)
    val found = augment(inc, valuesPerVar, u0, scratch, queue, parent, visited) { vid ->
        if (vid == oldVid) -1 else inc.matchVal[vid]
    }
    if (found < 0) return unmatched(inc, queue, found)
    var cur = (found ushr 32).toInt()
    var chosen = found.toInt()

    var crossScc = false
    if (chosen != oldVid) inc.matchVal[oldVid] = -1
    while (cur != -1) {
        val prevMatch = inc.matchVar[cur]
        if (crossesScc(inc, cur, chosen, dirtyLabels)) crossScc = true
        if (cur != u0 && crossesScc(inc, cur, prevMatch, dirtyLabels)) crossScc = true
        inc.matchVar[cur] = chosen
        inc.matchVal[chosen] = cur
        chosen = prevMatch
        cur = parent[cur]
    }
    return if (crossScc) REPAIR_CROSS else REPAIR_LOCAL
}

// Whether the reversed edge between variable `i` and value `vid` left its SCC; otherwise that SCC is marked dirty.
private fun crossesScc(inc: ReginIncrementalState, i: Int, vid: Int, dirtyLabels: IntHashSet): Boolean {
    if (inc.sccId[i] != inc.sccId[inc.n + vid]) return true
    dirtyLabels.add(inc.sccId[i])
    return false
}

// The Hall violator an exhausted search left in `queue`.
private fun unmatched(inc: ReginIncrementalState, queue: IntArray, found: Long): MatchingRepairOutcome =
    MatchingRepairOutcome(IntArray((-found - 1L).toInt()) { inc.vars[queue[it]] }, false)

// Searches from `u0`, first inside its SCC when its old value shares it. Returns packed `(endVar shl 32) | endVal`
// when an augmenting path reaches a free value, or `-(tail + 1)` when exhausted so `queue[0 until tail]` holds the
// Hall violator variables.
@Suppress("LongParameterList")
private inline fun augment(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    u0: Int,
    scratch: ReginDirtyScratch?,
    queue: IntArray,
    parent: IntArray,
    visited: IntArray,
    holderOf: (vid: Int) -> Int,
): Long {
    val n = inc.n
    var restrictScc = if (inc.sccId[u0] == inc.sccId[n + inc.matchVar[u0]]) inc.sccId[u0] else -1
    while (true) {
        val stamp = nextVisitStamp(scratch, visited, inc.valueCap)
        var head = 0
        var tail = 1
        queue[0] = u0
        parent[u0] = -1
        while (head < tail) {
            val u = queue[head++]
            for (vid in valuesPerVar[u]) {
                if (restrictScc >= 0 && inc.sccId[n + vid] != restrictScc) continue
                if (visited[vid] == stamp) continue
                visited[vid] = stamp
                val holder = holderOf(vid)
                if (holder == -1) return (u.toLong() shl 32) or (vid.toLong() and 0xFFFFFFFFL)
                if (restrictScc >= 0 && inc.sccId[holder] != restrictScc) continue
                parent[holder] = u
                queue[tail++] = holder
            }
        }
        if (restrictScc < 0) return -(tail.toLong() + 1L)
        restrictScc = -1
    }
}

private fun repairMultipleBrokenMatches(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    exposedVars: IntArrayList,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): MatchingRepairOutcome {
    val n = inc.n
    val cap = inc.valueCap
    val workMatchVar = IntArray(n)
    val workMatchVal = IntArray(cap)
    inc.matchVar.copyInto(workMatchVar)
    inc.matchVal.copyInto(workMatchVal)
    val broken = BooleanArray(n)
    for (k in 0 until exposedVars.size) {
        val u = exposedVars[k]
        broken[u] = true
        val oldVid = workMatchVar[u]
        if (oldVid >= 0) workMatchVal[oldVid] = -1
        workMatchVar[u] = -1
    }
    val queue = scratch?.bfsQueue ?: IntArray(n)
    val parent = scratch?.parentVar ?: IntArray(n)
    val visited = scratch?.visitedStamp ?: IntArray(cap)
    for (k in 0 until exposedVars.size) {
        val u0 = exposedVars[k]
        val found = augment(inc, valuesPerVar, u0, scratch, queue, parent, visited) { workMatchVal[it] }
        if (found < 0) return unmatched(inc, queue, found)
        var cur = (found ushr 32).toInt()
        var chosen = found.toInt()
        while (cur != -1) {
            val prevMatch = workMatchVar[cur]
            workMatchVar[cur] = chosen
            workMatchVal[chosen] = cur
            chosen = prevMatch
            cur = parent[cur]
        }
    }
    return commitRepairedMatching(inc, workMatchVar, workMatchVal, broken, dirtyLabels)
}

// Commits only changed slots to the reversible arrays and checks whether any reversed edge crossed old SCCs.
private fun commitRepairedMatching(
    inc: ReginIncrementalState,
    workMatchVar: IntArray,
    workMatchVal: IntArray,
    broken: BooleanArray,
    dirtyLabels: IntHashSet,
): MatchingRepairOutcome {
    val n = inc.n
    var crossScc = false
    for (i in 0 until n) {
        val oldVid = inc.matchVar[i]
        val newVid = workMatchVar[i]
        if (oldVid == newVid) continue
        if (crossesScc(inc, i, newVid, dirtyLabels)) crossScc = true
        if (!broken[i] && crossesScc(inc, i, oldVid, dirtyLabels)) crossScc = true
        if (workMatchVal[oldVid] == -1) inc.matchVal[oldVid] = -1
    }
    for (i in 0 until n) {
        val newVid = workMatchVar[i]
        if (inc.matchVar[i] == newVid) continue
        inc.matchVar[i] = newVid
        inc.matchVal[newVid] = i
    }
    return if (crossScc) REPAIR_CROSS else REPAIR_LOCAL
}

private fun nextVisitStamp(scratch: ReginDirtyScratch?, visited: IntArray, cap: Int): Int {
    if (scratch == null) {
        visited.fill(0, 0, cap)
        return 1
    }
    var next = scratch.visitStamp + 1
    if (next == Int.MAX_VALUE) {
        visited.fill(0, 0, visited.size)
        next = 1
    }
    scratch.visitStamp = next
    return next
}

// Orients the graph (matched value→var, unmatched var→value) and prunes unmatched edges with no support.
// Null dirtyLabels relabels every SCC; otherwise only the dirty components are re-decomposed, since a
// deletion can only split its own component. Canonical min-node labels make both paths agree.
@Suppress("LongParameterList")
private fun reginSccReachPrune(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyLabels: IntHashSet?,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val total = inc.total
    val hasFreeValue = inc.valueCap > inc.n
    // With no free values and dirtyLabels != null, every surviving edge stayed intra-SCC prior to this fire,
    // so only components in dirtyLabels can split or lose support; build the dirty subgraph directly from rows
    // and orient the full graph lazily only if an unsupported edge is actually pruned.
    if (!hasFreeValue && dirtyLabels != null) {
        if (dirtyLabels.isEmpty()) return null
        return reginDirtySccAndPrune(state, vars, cache, inc, valuesPerVar, dirtyLabels, premises, mirror)
    }
    val adj: Array<IntArrayList>
    val reached: ReginReachability?
    if (hasFreeValue) {
        val (forward, reverse) = cache.graph.buffers(total)
        orientMatchedGraph(inc, valuesPerVar, forward, reverse)
        adj = forward
        reached = ReginReachability(inc.n, total).also { r ->
            r.markFreePaths(reverse) { inc.matchVal[it] == -1 }
        }
    } else {
        adj = cache.graph.forwardBuffers(total)
        orientForwardMatchedGraph(inc, valuesPerVar, adj)
        reached = null
    }
    relabelScc(state, adj, inc, dirtyLabels)
    return pruneUnsupportedEdges(state, vars, cache, inc, valuesPerVar, adj, reached, premises, mirror)
}

@Suppress("LongParameterList")
private fun reginDirtySccAndPrune(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyLabels: IntHashSet,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val total = inc.total
    val scratch = state.dirtyScratch(total)
    val dirtyNodes = recomputeDirtySccFromRows(state, inc, valuesPerVar, dirtyLabels, scratch)
    if (dirtyNodes.size == 0) return null
    return pruneDirtyUnsupportedEdges(state, vars, cache, inc, valuesPerVar, dirtyNodes, premises, mirror)
}

private fun recomputeDirtySccFromRows(
    state: PropagationState,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyLabels: IntHashSet,
    scratch: ReginDirtyScratch?,
): IntArrayList {
    val n = inc.n
    val total = inc.total
    val compact = scratch?.compact ?: IntArray(total)
    val dirtyNodes = scratch?.nodes ?: IntArrayList()
    dirtyNodes.clear()
    for (node in 0 until total) {
        if (dirtyLabels.contains(inc.sccId[node])) {
            compact[node] = dirtyNodes.size
            dirtyNodes.add(node)
        }
    }
    val d = dirtyNodes.size
    if (d == 0) return dirtyNodes
    val sub = scratch?.sub ?: Array(d) { IntArrayList() }
    for (c in 0 until d) {
        sub[c].clear()
        val u = dirtyNodes[c]
        val uScc = inc.sccId[u]
        if (u < n) {
            val matched = inc.matchVar[u]
            for (vid in valuesPerVar[u]) {
                if (vid == matched) continue
                val vNode = n + vid
                if (inc.sccId[vNode] == uScc) sub[c].add(compact[vNode])
            }
        } else {
            val holder = inc.matchVal[u - n]
            if (holder >= 0 && inc.sccId[holder] == uScc) sub[c].add(compact[holder])
        }
    }
    val rawSub = state.reginTarjanScc(sub, d)
    val canonSub = scratch?.canonical ?: IntArray(d)
    canonSub.fill(Int.MAX_VALUE, 0, d)
    for (c in 0 until d) {
        val r = rawSub[c]
        if (dirtyNodes[c] < canonSub[r]) canonSub[r] = dirtyNodes[c]
    }
    for (c in 0 until d) inc.sccId[dirtyNodes[c]] = canonSub[rawSub[c]]
    return dirtyNodes
}

@Suppress("LongParameterList")
private fun pruneDirtyUnsupportedEdges(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    dirtyNodes: IntArrayList,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val n = inc.n
    val total = inc.total
    var adj: Array<IntArrayList>? = null
    var hallReach: ReginReachability? = null
    var sccHallVars: MutableIntObjectMap<IntArray>? = null
    var hallReasons: MutableIntObjectMap<IntArray>? = null
    for (c in 0 until dirtyNodes.size) {
        val i = dirtyNodes[c]
        if (i >= n) continue
        val matched = inc.matchVar[i]
        val iScc = inc.sccId[i]
        for (vid in valuesPerVar[i]) {
            if (matched == vid) continue
            val vNode = n + vid
            val vScc = inc.sccId[vNode]
            if (iScc == vScc) continue
            val forward = adj ?: cache.graph.forwardBuffers(total).also {
                orientForwardMatchedGraph(inc, valuesPerVar, it)
                adj = it
            }
            val reach = hallReach ?: ReginReachability(n, total).also { hallReach = it }
            val hallMap = sccHallVars ?: MutableIntObjectMap<IntArray>().also { sccHallVars = it }
            val hall = hallMap.getOrPut(vScc) { reach.hall(vNode, forward, vars) }
            val reasonMap = hallReasons ?: MutableIntObjectMap<IntArray>().also { hallReasons = it }
            val cached = reasonMap.getOrPut(vScc) { hallReason(state, hall, premises) ?: ROOT_HALL_REASON }
            val ant = if (cached === ROOT_HALL_REASON) null else cached
            val value = cache.valueOfId[vid]
            if (!state.excludeIntValue(vars[i], value, ant) || mirror?.remove(i, value, ant) == false) {
                val withI = hall.copyOf(hall.size + 1)
                withI[hall.size] = vars[i]
                return withI
            }
        }
    }
    return null
}

// The passes are separate methods so each compiles apart: one body holding every loop is recompiled whole for each
// loop it enters on-stack.
private fun orientMatchedGraph(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    adj: Array<IntArrayList>,
    radj: Array<IntArrayList>,
) {
    val n = inc.n
    for (i in 0 until n) {
        val matched = inc.matchVar[i]
        for (vid in valuesPerVar[i]) {
            val vNode = n + vid
            if (matched == vid) {
                adj[vNode].add(i)
                radj[i].add(vNode)
            } else {
                adj[i].add(vNode)
                radj[vNode].add(i)
            }
        }
    }
}

private fun orientForwardMatchedGraph(
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    adj: Array<IntArrayList>,
) {
    val n = inc.n
    for (i in 0 until n) {
        val matched = inc.matchVar[i]
        for (vid in valuesPerVar[i]) {
            val vNode = n + vid
            if (matched == vid) {
                adj[vNode].add(i)
            } else {
                adj[i].add(vNode)
            }
        }
    }
}

// Canonical min-node labels are written reversibly, a no-op for unchanged components. An empty dirtyLabels
// means no intra-component deletion, so every label is still valid.
private fun relabelScc(
    state: PropagationState,
    adj: Array<IntArrayList>,
    inc: ReginIncrementalState,
    dirtyLabels: IntHashSet?,
) {
    if (dirtyLabels == null) {
        relabelAllScc(state, adj, inc, state.dirtyScratch(inc.total))
    } else if (!dirtyLabels.isEmpty()) {
        reginRecomputeDirtyScc(state, adj, inc, dirtyLabels)
    }
}

private fun relabelAllScc(
    state: PropagationState,
    adj: Array<IntArrayList>,
    inc: ReginIncrementalState,
    scratch: ReginDirtyScratch?,
) {
    val total = inc.total
    val raw = state.reginTarjanScc(adj, total)
    val canon = scratch?.canonical ?: IntArray(total)
    canon.fill(Int.MAX_VALUE, 0, total)
    for (node in 0 until total) if (node < canon[raw[node]]) canon[raw[node]] = node
    for (node in 0 until total) inc.sccId[node] = canon[raw[node]]
}

// Sentinel storing a null (root-level) Hall reason in a primitive-keyed map without boxing keys.
private val ROOT_HALL_REASON = IntArray(0)

// Prune unsupported unmatched edges: different SCC and not reachable from a free value.
@Suppress("LongParameterList")
private fun pruneUnsupportedEdges(
    state: PropagationState,
    vars: IntArray,
    cache: ReginCache,
    inc: ReginIncrementalState,
    valuesPerVar: Array<IntArray>,
    adj: Array<IntArrayList>,
    reached: ReginReachability?,
    premises: IntArray,
    mirror: ReginDeletionMirror?,
): IntArray? {
    val n = inc.n
    var hallReach = reached
    var sccHallVars: MutableIntObjectMap<IntArray>? = null
    var hallReasons: MutableIntObjectMap<IntArray>? = null
    for (i in 0 until n) {
        val matched = inc.matchVar[i]
        val iScc = inc.sccId[i]
        for (vid in valuesPerVar[i]) {
            if (matched == vid) continue
            val vNode = n + vid
            val vScc = inc.sccId[vNode]
            if (iScc == vScc) continue
            if (reached != null && reached[vNode]) continue
            val reach = hallReach ?: ReginReachability(n, inc.total).also { hallReach = it }
            val hallMap = sccHallVars ?: MutableIntObjectMap<IntArray>().also { sccHallVars = it }
            val hall = hallMap.getOrPut(vScc) { reach.hall(vNode, adj, vars) }
            val reasonMap = hallReasons ?: MutableIntObjectMap<IntArray>().also { hallReasons = it }
            val cached = reasonMap.getOrPut(vScc) { hallReason(state, hall, premises) ?: ROOT_HALL_REASON }
            val ant = if (cached === ROOT_HALL_REASON) null else cached
            val value = cache.valueOfId[vid]
            if (!state.excludeIntValue(vars[i], value, ant) || mirror?.remove(i, value, ant) == false) {
                val withI = hall.copyOf(hall.size + 1)
                withI[hall.size] = vars[i]
                return withI
            }
        }
    }
    return null
}

internal class ReginDirtyScratch(val capacity: Int) {
    val compact = IntArray(capacity)
    val nodes = IntArrayList()
    val sub = Array(capacity) { IntArrayList() }
    val canonical = IntArray(capacity)
    val bfsQueue = IntArray(capacity)
    val parentVar = IntArray(capacity)
    val visitedStamp = IntArray(capacity)
    var visitStamp: Int = 0
    val dirtyLabels = IntHashSet()
    val exposedVars = IntArrayList()
}

private fun PropagationState.dirtyScratch(total: Int): ReginDirtyScratch? {
    if (total > REGIN_RETAINED_DIRTY_NODES) return null
    val current = reginDirtyScratch
    if (current != null && current.capacity >= total) return current
    val capacity = maxOf(total, (current?.capacity ?: 0) * 2).coerceAtMost(REGIN_RETAINED_DIRTY_NODES)
    return ReginDirtyScratch(capacity).also { reginDirtyScratch = it }
}

// Keeps only edges between endpoints with the same previous label, so distinct dirty components never merge.
private fun reginRecomputeDirtyScc(
    state: PropagationState,
    adj: Array<IntArrayList>,
    inc: ReginIncrementalState,
    dirtyLabels: IntHashSet,
) {
    val total = inc.total
    val scratch = state.dirtyScratch(total)
    // Only nodes in a dirty component are read through compact, and every such slot is overwritten.
    val compact = scratch?.compact ?: IntArray(total)
    val dirtyNodes = scratch?.nodes ?: IntArrayList()
    dirtyNodes.clear()
    for (node in 0 until total) {
        if (dirtyLabels.contains(inc.sccId[node])) {
            compact[node] = dirtyNodes.size
            dirtyNodes.add(node)
        }
    }
    val d = dirtyNodes.size
    // When one component covers the whole graph, adj already contains only intra-component edges.
    if (d == total && dirtyLabels.size == 1) {
        relabelAllScc(state, adj, inc, scratch)
        return
    }
    val sub = scratch?.sub ?: Array(d) { IntArrayList() }
    for (c in 0 until d) {
        sub[c].clear()
        val u = dirtyNodes[c]
        val a = adj[u]
        for (k in 0 until a.size) {
            val w = a[k]
            if (inc.sccId[w] == inc.sccId[u]) sub[c].add(compact[w])
        }
    }
    val rawSub = state.reginTarjanScc(sub, d)
    val canonSub = scratch?.canonical ?: IntArray(d)
    canonSub.fill(Int.MAX_VALUE, 0, d)
    for (c in 0 until d) {
        val r = rawSub[c]
        if (dirtyNodes[c] < canonSub[r]) canonSub[r] = dirtyNodes[c]
    }
    for (c in 0 until d) inc.sccId[dirtyNodes[c]] = canonSub[rawSub[c]]
}
