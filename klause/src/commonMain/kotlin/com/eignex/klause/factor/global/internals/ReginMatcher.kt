package com.eignex.klause.factor.global.internals

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.RevRef
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableLongIntMap

internal fun interface ReginDeletionMirror {
    fun remove(row: Int, value: Long, reason: IntArray?): Boolean
}

// Domain-consistency filtering for the alldifferent family (`AllDifferent` and both permutations of
// `Inverse`). Returns null after pruning, or the Hall-violator variable ids on infeasibility.
//
// Régin, "A filtering algorithm for constraints of difference in CSPs", AAAI 1994,
// https://mlanthology.org/aaai/1994/regin1994aaai-filtering
//
// Reachability walks the reverse graph from free values: a free value is a sink in the forward orientation,
// so a forward walk would reach nothing and wrongly prune every slack edge.
//
// Each value in `exceptSet` becomes `n` capacity-1 copies, turning `alldifferent_except` into a pure
// alldifferent over the expanded universe; excepted values are never pruned and the copies keep the
// pigeonhole shortcut from misfiring.
//
// Antecedents come from `hallReason` over the sharp Hall set, citing bounds and holes as
// `collectHoleAndBoundAntecedents` does, so learned clauses stay sound under holes.
internal fun reginFilter(
    state: PropagationState,
    filteredVars: IntArray,
    exceptSet: LongHashSet,
    cache: ReginCache? = null,
    premises: IntArray = emptyIntArray(),
    tag: Int = 0,
    mirror: ReginDeletionMirror? = null,
): IntArray? {
    val n = filteredVars.size
    if (n < 2) return null

    // A domain too large to walk would make the value graph enumerate its span. Excepted values may repeat,
    // so that variant falls back to fixed non-excepted values rather than Hall intervals.
    if (filteredVars.any {
            state.intDomains[it].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null || hasUnexplainableHoleGap(state, it)
        }
    ) {
        return if (exceptSet.isEmpty()) boundsAllDifferentFilter(state, filteredVars, premises, tag)
        else filterFixedDistinctness(state, filteredVars, exceptSet, premises)
    }

    // The previous fixpoint still holds when no domain changed. The cached refs only miss after a backtrack
    // restores a different IntDomain, never falsely match, so they need no snapshot.
    if (cache != null && cache.fixpointHolds(state, filteredVars)) return null

    if (cache != null && exceptSet.isEmpty()) return reginIncremental(state, filteredVars, cache, premises, mirror)

    return reginFallbackFilter(state, filteredVars, exceptSet, cache, premises, n)
}

@Suppress("LongParameterList")
private fun reginFallbackFilter(
    state: PropagationState,
    filteredVars: IntArray,
    exceptSet: LongHashSet,
    cache: ReginCache?,
    premises: IntArray,
    n: Int,
): IntArray? {
    // Each except value gets n contiguous capacity-1 copy ids so up to n variables share it.
    val valueId = MutableLongIntMap()
    val exceptBase = MutableLongIntMap() // except value → first of its n copy ids
    val idToValue = LongArrayList()
    val valuesPerVar = Array(n) { i ->
        val d = state.intDomains[filteredVars[i]]
        val list = IntArrayList()
        d.values.forEach { v ->
            if (v in exceptSet) {
                var base = exceptBase.getOrDefault(v, -1)
                if (base < 0) {
                    base = idToValue.size
                    repeat(n) { idToValue.add(v) }
                    exceptBase.put(v, base)
                }
                for (c in 0 until n) list.add(base + c)
            } else {
                var id = valueId.getOrDefault(v, -1)
                if (id < 0) {
                    idToValue.add(v)
                    id = idToValue.size - 1
                    valueId.put(v, id)
                }
                list.add(id)
            }
        }
        list.toIntArray()
    }
    val numValues = idToValue.size
    if (numValues < n) return filteredVars

    val matchVar = IntArray(n) { -1 }
    val matchVal = IntArray(numValues) { -1 }
    // Warm start from the previous matching's surviving edges: pruning is matching-independent, so this
    // changes speed, not results.
    if (cache != null) {
        for (i in 0 until n) {
            if (!cache.matchedValue.containsKey(filteredVars[i])) continue
            val prev = cache.matchedValue.getOrDefault(filteredVars[i], 0L)
            if (prev !in state.intDomains[filteredVars[i]]) continue
            if (prev in exceptSet) {
                val base = exceptBase.getOrDefault(prev, -1)
                if (base < 0) continue
                for (c in 0 until n) {
                    if (matchVal[base + c] == -1) {
                        matchVar[i] = base + c
                        matchVal[base + c] = i
                        break
                    }
                }
            } else {
                val id = valueId.getOrDefault(prev, -1)
                if (id < 0) continue
                if (matchVal[id] == -1) {
                    matchVar[i] = id
                    matchVal[id] = i
                }
            }
        }
    }
    if (!reginHopcroftKarp(n, valuesPerVar, matchVar, matchVal, IntArray(n), IntArray(n))) {
        return reginHallViolator(valuesPerVar, matchVar, matchVal, filteredVars)
    }

    val total = n + numValues
    val (adj, radj) = cache?.graph?.buffers(total)
        ?: (Array(total) { IntArrayList() } to Array(total) { IntArrayList() })
    forEachMatchedArc(n, valuesPerVar, { matchVar[it] }) { from, to ->
        adj[from].add(to)
        radj[to].add(from)
    }

    val reachedFromFree = ReginReachability(n, total)
    reachedFromFree.markFreePaths(radj) { matchVal[it] == -1 }
    val sccId = state.reginTarjanScc(adj, total)

    // An unmatched edge in a different SCC and unreachable from a free value is in no maximum matching.
    val cuts = ReginHallCuts(state, filteredVars, reachedFromFree, adj, premises, mirror = null)
    for (i in 0 until n) {
        for (vid in valuesPerVar[i]) {
            if (matchVar[i] == vid) continue
            val value = idToValue[vid]
            if (value in exceptSet) continue
            val valNode = n + vid
            if (sccId[i] == sccId[valNode]) continue
            if (reachedFromFree[valNode]) continue
            val conflict = cuts.exclude(i, value, valNode, sccId[valNode])
            if (conflict != null) return conflict
        }
    }
    if (cache != null) {
        cache.matchedValue.clear()
        for (i in 0 until n) {
            if (matchVar[i] != -1) cache.matchedValue.put(filteredVars[i], idToValue[matchVar[i]])
        }
        cache.recordFixpoint(state, filteredVars)
    }
    return null
}

// Warm-start state per factor. The matching is only a seed that reginFilter revalidates and completes, so it
// drifts across backtracks without a snapshot; staleness costs augmenting searches, never correctness.
internal class ReginCache {
    // Variable id → matched value.
    val matchedValue = MutableIntLongMap()

    // The variables and domain refs at the last fixpoint; a stale entry only misses, never falsely matches.
    private var lastVars: IntArray? = null
    private var lastDoms: Array<IntDomain?> = emptyArray()

    // Per-variable value-id rows cached by IntDomain ref so unchanged variables skip domain walks on re-fire.
    private var cachedRowVars: IntArray? = null
    private var cachedRowDoms: Array<IntDomain?> = emptyArray()
    private var cachedRows: Array<IntArray> = emptyArray()

    fun fixpointHolds(state: PropagationState, vars: IntArray): Boolean {
        val lv = lastVars ?: return false
        if (lv !== vars && !lv.contentEquals(vars)) return false
        for (i in vars.indices) if (lastDoms[i] !== state.intDomains[vars[i]]) return false
        return true
    }

    fun recordFixpoint(state: PropagationState, vars: IntArray) {
        if (lastDoms.size < vars.size) lastDoms = arrayOfNulls(vars.size)
        val lv = lastVars
        if (lv == null || (lv !== vars && !lv.contentEquals(vars))) lastVars = vars.copyOf()
        for (i in vars.indices) lastDoms[i] = state.intDomains[vars[i]]
    }

    fun valuesPerVar(state: PropagationState, vars: IntArray): Array<IntArray> {
        val n = vars.size
        val retain = retainMatchingRows(n) { state.intDomains[vars[it]].values.size }
        if (!retain) {
            return Array(n) { i ->
                val span = state.intDomains[vars[i]].values
                val ids = IntArray(span.size)
                var index = 0
                span.forEachValue { ids[index++] = idFor(it) }
                ids
            }
        }
        val rv = cachedRowVars
        if (rv == null || (rv !== vars && !rv.contentEquals(vars)) || cachedRows.size != n) {
            cachedRowVars = vars.copyOf()
            cachedRowDoms = arrayOfNulls(n)
            cachedRows = Array(n) { emptyIntArray() }
        }
        for (i in 0 until n) {
            val dom = state.intDomains[vars[i]]
            if (cachedRowDoms[i] === dom) continue
            val span = dom.values
            val ids = if (cachedRows[i].size == span.size) {
                cachedRows[i]
            } else {
                IntArray(span.size).also { cachedRows[i] = it }
            }
            var index = 0
            span.forEachValue { ids[index++] = idFor(it) }
            cachedRowDoms[i] = dom
        }
        return cachedRows
    }

    // A grow-only value universe gives values stable node ids across fires, which carrying reversible graph
    // state across fires requires.
    private val idOfValue = MutableLongIntMap()
    val valueOfId = LongArrayList()

    fun idFor(value: Long): Int {
        var id = idOfValue.getOrDefault(value, -1)
        if (id < 0) {
            id = valueOfId.size
            valueOfId.add(value)
            idOfValue.put(value, id)
        }
        return id
    }

    private var inc: ReginIncrementalState? = null

    // Recreated when the variable set changes or the universe outgrows its capacity; a fresh state starts
    // invalid, forcing a rebuild.
    fun incrementalForKnownValues(state: PropagationState, vars: IntArray): ReginIncrementalState {
        val need = valueOfId.size
        val cur = inc
        if (cur == null || (cur.vars !== vars && !cur.vars.contentEquals(vars)) || cur.valueCap < need) {
            val cap = maxOf(need, cur?.valueCap ?: 0)
            return ReginIncrementalState(state, vars, cap).also { inc = it }
        }
        return cur
    }

    val graph = ReginGraphScratch()

    // The Hall violator of the latest propagate failure, read right after by the analyzer. It lives in the
    // per-session cache, not the factor, so workers sharing one Problem never read another session's reason.
    var conflictVars: IntArray? = null
}

// Bound both the outer array and the sum of live row lengths. Larger matchings use transient rows.
internal inline fun retainMatchingRows(n: Int, rowSize: (Int) -> Int): Boolean {
    if (n > REGIN_RETAINED_MATCHING_NODES) return false
    var remaining = REGIN_RETAINED_MATCHING_ENTRIES
    for (i in 0 until n) {
        remaining -= rowSize(i)
        if (remaining < 0) return false
    }
    return true
}

// Only the first total rows are live. Edges are rebuilt on every borrow, including after undo.
internal class ReginGraphScratch {
    private var adjBuf: Array<IntArrayList> = emptyArray()
    private var radjBuf: Array<IntArrayList> = emptyArray()

    fun buffers(total: Int): Pair<Array<IntArrayList>, Array<IntArrayList>> {
        val forward = forwardBuffers(total)
        for (i in 0 until total) radjBuf[i].clear()
        return forward to radjBuf
    }

    fun forwardBuffers(total: Int): Array<IntArrayList> {
        if (adjBuf.size < total) {
            val oldA = adjBuf
            val oldR = radjBuf
            adjBuf = Array(total) { if (it < oldA.size) oldA[it] else IntArrayList() }
            radjBuf = Array(total) { if (it < oldR.size) oldR[it] else IntArrayList() }
        }
        for (i in 0 until total) adjBuf[i].clear()
        return adjBuf
    }
}

// Matching and SCC labels on the undo trail, so a backtrack restores them in O(changes). Variable i is
// node i, value-id j is node n + j.
internal class ReginIncrementalState(state: PropagationState, val vars: IntArray, val valueCap: Int) {
    val n = vars.size
    val total = n + valueCap

    // Drops to 0 after a backtrack above the seeding level, forcing a rebuild.
    val valid = RevInt(state, 0)

    // -1 when unmatched or free.
    val matchVar = RevIntArray(state, n, -1)
    val matchVal = RevIntArray(state, valueCap, -1)

    // Each component labelled by its minimum node id.
    val sccId = RevIntArray(state, total, -1)

    // Each variable's domain at its last fire, the delta base; current ⊆ domRef holds forward.
    val domRef = Array(n) { RevRef<IntDomain?>(state, null) }
}

// Completes a partial seed to a maximum matching in place, O(|E|·√n). True iff every variable is matched;
// on false the caller runs reginTryAugment from a free variable to recover the Hall violator.
// Hopcroft, Karp, "An n^5/2 algorithm for maximum matchings in bipartite graphs", SIAM J. Comput. 2(4),
// 1973, https://doi.org/10.1137/0202019
internal fun reginHopcroftKarp(
    n: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    distScratch: IntArray,
    queueScratch: IntArray,
): Boolean {
    val unmatchedLayer = Int.MAX_VALUE
    while (true) {
        // Layer variables by BFS distance from the free variables over alternating edges; a free
        // value reached in the sweep means an augmenting path of the current shortest length exists.
        var qHead = 0
        var qTail = 0
        for (i in 0 until n) {
            if (matchVar[i] == -1) {
                distScratch[i] = 0
                queueScratch[qTail++] = i
            } else {
                distScratch[i] = unmatchedLayer
            }
        }
        var augmentingPathExists = false
        while (qHead < qTail) {
            val u = queueScratch[qHead++]
            val vids = valuesPerVar[u]
            for (k in vids.indices) {
                val holder = matchVal[vids[k]]
                if (holder == -1) {
                    augmentingPathExists = true
                } else if (distScratch[holder] == unmatchedLayer) {
                    distScratch[holder] = distScratch[u] + 1
                    queueScratch[qTail++] = holder
                }
            }
        }
        if (!augmentingPathExists) break
        for (i in 0 until n) {
            if (matchVar[i] == -1) reginHkAugment(i, valuesPerVar, matchVar, matchVal, distScratch)
        }
    }
    for (i in 0 until n) if (matchVar[i] == -1) return false
    return true
}

// After a failed `reginHopcroftKarp`, the first unmatched variable and the occupants of every value its search visits:
// their domains lie within those values. Positions are mapped through `vars` when given.
internal fun reginHallViolator(
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    vars: IntArray? = null,
): IntArray {
    val first = matchVar.indexOf(-1)
    val visited = BooleanArray(matchVal.size)
    reginTryAugment(first, valuesPerVar, matchVar, matchVal, visited)
    val hall = IntArrayList()
    hall.add(vars?.get(first) ?: first)
    for (vid in visited.indices) {
        val holder = matchVal[vid]
        if (visited[vid] && holder >= 0) hall.add(vars?.get(holder) ?: holder)
    }
    return hall.toIntArray()
}

// The matching graph's arcs in row order: matched value→var, unmatched var→value. Variables are nodes 0 until n and
// value ids the nodes after them.
internal inline fun forEachMatchedArc(
    n: Int,
    valuesPerVar: Array<IntArray>,
    matched: (Int) -> Int,
    arc: (from: Int, to: Int) -> Unit,
) {
    for (i in 0 until n) {
        val own = matched(i)
        for (vid in valuesPerVar[i]) {
            if (vid == own) arc(n + vid, i) else arc(i, n + vid)
        }
    }
}

// Marks a dead-ended variable so a later free variable in the same phase skips it.
private fun reginHkAugment(
    u: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    dist: IntArray,
): Boolean {
    val vids = valuesPerVar[u]
    for (k in vids.indices) {
        val vid = vids[k]
        val holder = matchVal[vid]
        if (holder == -1 || (
                dist[holder] == dist[u] + 1 && reginHkAugment(
                    holder,
                    valuesPerVar,
                    matchVar,
                    matchVal,
                    dist,
                )
                )
        ) {
            matchVar[u] = vid
            matchVal[vid] = u
            return true
        }
    }
    dist[u] = Int.MAX_VALUE
    return false
}

internal fun reginTryAugment(
    i: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    visited: BooleanArray,
): Boolean {
    for (vid in valuesPerVar[i]) {
        if (visited[vid]) continue
        visited[vid] = true
        val holder = matchVal[vid]
        if (holder == -1 || reginTryAugment(holder, valuesPerVar, matchVar, matchVal, visited)) {
            matchVar[i] = vid
            matchVal[vid] = i
            return true
        }
    }
    return false
}

internal class ReginTarjanScratch(capacity: Int) {
    val sccId = IntArray(capacity)
    val components = StrongComponentScratch(capacity)
}

private fun PropagationState.tarjanScratch(total: Int): ReginTarjanScratch {
    if (total > REGIN_RETAINED_TARJAN_NODES) return ReginTarjanScratch(total)
    val current = reginTarjanScratch
    if (current != null && current.sccId.size >= total) return current
    val capacity = maxOf(total, (current?.sccId?.size ?: 0) * 2).coerceAtMost(REGIN_RETAINED_TARJAN_NODES)
    return ReginTarjanScratch(capacity).also { reginTarjanScratch = it }
}

// The first total labels belong to the caller until the next traversal on this state.
internal fun PropagationState.reginTarjanScc(adj: Array<IntArrayList>, total: Int): IntArray {
    val scratch = tarjanScratch(total)
    labelStrongComponents(adj, total, scratch.components, scratch.sccId) { it }
    return scratch.sccId
}
