package com.eignex.klause.factor.global.internals

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.RETAINED_AFFINE_GRAPH_NODES
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.RevRef
import com.eignex.klause.util.StrongComponentScratch
import com.eignex.klause.util.labelStrongComponents
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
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
// Antecedents come from `hallReason` over the sharp Hall set, citing bounds and holes as
// `collectHoleAndBoundAntecedents` does, so learned clauses stay sound under holes.
internal fun reginFilter(
    state: PropagationState,
    filteredVars: IntArray,
    exceptSet: LongHashSet,
    cache: ReginCache,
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

    if (cache.fixpointHolds(state, filteredVars)) return null
    return reginIncremental(state, filteredVars, cache, premises, mirror)
}

internal interface ReginValueIndex {
    val size: Int
    fun idFor(row: Int, source: Long): Int
}

// Excepted values have private nodes per position. No other row can compete for them.
internal class ExceptValueIndex(private val except: LongHashSet) : ReginValueIndex {
    private val shared = ValueIds()
    private val privateIds = MutableIntObjectMap<MutableLongIntMap>()
    override val size: Int get() = shared.valueOfId.size

    override fun idFor(row: Int, source: Long): Int {
        if (source !in except) return shared.idFor(source)
        val local = privateIds.getOrPut(row) { MutableLongIntMap() }
        val id = local.getOrDefault(source, -1)
        if (id >= 0) return id
        val next = size
        local.put(source, next)
        shared.valueOfId.add(source)
        return next
    }
}

internal class ReginCache(
    private val index: ReginValueIndex? = null,
    val affineReason: ((PropagationState, IntArray) -> IntArray?)? = null,
) {
    private val ids = ValueIds()
    private val size: Int get() = index?.size ?: ids.valueOfId.size

    fun idFor(row: Int, value: Long): Int = index?.idFor(row, value) ?: ids.idFor(value)

    private var lastVars: IntArray? = null
    private var lastDoms: Array<IntDomain?> = emptyArray()

    fun fixpointHolds(state: PropagationState, vars: IntArray): Boolean {
        if (pendingCuts != null && holdsPendingCuts(state, vars)) return false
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

    private var rows: ReginRows? = null
    var matching: ReginMatching? = null
    var seed: IntArray? = null
        private set
    private var pendingCuts: ReginHallCuts? = null
    private var pauseCounter = 0

    internal fun holdsPendingCuts(state: PropagationState, vars: IntArray): Boolean {
        val cuts = pendingCuts ?: return false
        if (cuts.inc === inc && cuts.inc.pauseEpoch.value == cuts.epoch && cuts.holdsDomains(state, vars)) return true
        pendingCuts = null
        return false
    }

    internal fun resumeCuts(state: PropagationState, vars: IntArray, premises: IntArray): ReginHallCuts? {
        val cuts = pendingCuts ?: return null
        if (cuts.inc === inc && cuts.inc.pauseEpoch.value == cuts.epoch && cuts.holds(state, vars, premises)) {
            return cuts
        }
        pendingCuts = null
        return null
    }

    internal fun pauseCuts(state: PropagationState, cuts: ReginHallCuts, prevLabelsValid: Int) {
        val epoch = ++pauseCounter
        cuts.epoch = epoch
        cuts.restoreLabelsValid = prevLabelsValid
        cuts.captureDomains(state)
        cuts.inc.pauseEpoch.set(epoch)
        cuts.inc.labelsValid.set(0)
        pendingCuts = cuts
    }

    internal fun clearPendingCuts() {
        pendingCuts = null
    }

    fun valuesPerVar(state: PropagationState, vars: IntArray): Array<IntArray> {
        val old = rows
        if (old != null && old.holds(state, vars)) return old.advance(state, this)
        // Layer distances depend on every edge. Completed matches can still seed
        // a different graph once each edge has been checked against its new row.
        matching?.let { seed = it.matchVar }
        matching = null
        if (old != null && (old.vars === vars || old.vars.contentEquals(vars))) {
            old.refresh(state)
            return old.advance(state, this)
        }
        val fresh = ReginRows(state, vars)
        rows = fresh
        return fresh.advance(state, this)
    }

    fun aliasesChanged(state: PropagationState): Boolean {
        val built = checkNotNull(rows)
        return checkNotNull(inc).aliased && !built.holds(state, built.vars)
    }

    private val fixed = IntArrayList()

    // A surviving singleton was already excluded from all its peers. Undo restores
    // both the exclusions and the domain references that justify skipping them.
    fun newlyFixed(state: PropagationState, vars: IntArray): IntArrayList {
        fixed.clear()
        if (rows?.holds(state, vars) == true) return fixed
        if (holdsPendingCuts(state, vars)) return fixed
        val prior = inc?.takeIf { it.valid.value != 0 && (it.vars === vars || it.vars.contentEquals(vars)) }
        for (i in vars.indices) {
            val current = state.intDomains[vars[i]]
            if (!current.isFixed) continue
            val old = prior?.domRef?.get(i)?.value
            if (old == null || !old.isFixed || old.min != current.min) fixed.add(i)
        }
        return fixed
    }

    fun source(i: Int, k: Int, vid: Int): Long =
        if (index == null) ids.valueOfId[vid] else checkNotNull(rows).domains[i].values.valueAt(k)

    fun finish() {
        seed = null
        matching = null
        pendingCuts = null
        val built = rows ?: return
        if (!retainMatchingRows(built.vars.size) { built.values[it].size }) rows = null
    }

    private var inc: ReginIncrementalState? = null

    // Recreated when the variable set changes or the universe outgrows its capacity; a fresh state starts
    // invalid, forcing a rebuild.
    fun incrementalForKnownValues(state: PropagationState, vars: IntArray): ReginIncrementalState {
        val need = size
        val cur = inc
        if (cur == null || (cur.vars !== vars && !cur.vars.contentEquals(vars)) || cur.valueCap < need) {
            val cap = maxOf(need, cur?.valueCap ?: 0)
            return ReginIncrementalState(state, vars, cap, affineReason != null).also { inc = it }
        }
        return cur
    }

    private val graph = ReginGraphScratch()

    fun graph(state: PropagationState, total: Int): ReginGraphScratch {
        if (affineReason == null) return graph
        if (total > RETAINED_AFFINE_GRAPH_NODES) return ReginGraphScratch()
        return state.affineDistinctGraph ?: ReginGraphScratch().also { state.affineDistinctGraph = it }
    }

    // The Hall violator of the latest propagate failure, read right after by the analyzer. It lives in the
    // per-session cache, not the factor, so workers sharing one Problem never read another session's reason.
    var conflictVars: IntArray? = null
}

// A paused row and its matching belong to this exact vector of immutable domains.
private class ReginRows(state: PropagationState, val vars: IntArray) {
    val domains = Array(vars.size) { state.intDomains[vars[it]] }
    val values = Array(vars.size) { emptyIntArray() }
    private var row = 0
    private var edge = 0
    private var source = 0L
    private var filling = false

    fun holds(state: PropagationState, current: IntArray): Boolean =
        (vars === current || vars.contentEquals(current)) &&
            vars.indices.all { domains[it] === state.intDomains[vars[it]] }

    fun refresh(state: PropagationState) {
        if (filling) values[row] = emptyIntArray()
        for (i in vars.indices) {
            val current = state.intDomains[vars[i]]
            if (domains[i] === current) continue
            domains[i] = current
            values[i] = emptyIntArray()
        }
        row = 0
        edge = 0
        filling = false
    }

    fun advance(state: PropagationState, cache: ReginCache): Array<IntArray> {
        while (row < vars.size) {
            val domain = domains[row]
            if (values[row].isEmpty()) {
                values[row] = IntArray(domain.values.size)
                source = domain.min
                filling = true
            } else if (!filling) {
                row++
                continue
            }
            val ids = values[row]
            while (edge < ids.size) {
                state.checkFiniteWork()
                ids[edge++] = cache.idFor(row, source)
                if (edge < ids.size) source = domain.higher(source)
            }
            row++
            filling = false
            edge = 0
        }
        return values
    }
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
internal class ReginIncrementalState(state: PropagationState, val vars: IntArray, val valueCap: Int, affine: Boolean) {
    val aliased = IntHashSet().let { seen -> vars.any { !seen.add(it) } }
    val hallVars = if (affine) IntArray(vars.size) { it } else vars
    val n = vars.size
    val total = n + valueCap

    // Drops to 0 after a backtrack above the seeding level, forcing a rebuild.
    val valid = RevInt(state, 0)

    // -1 when unmatched or free.
    val matchVar = RevIntArray(state, n, -1)
    val matchVal = RevIntArray(state, valueCap, -1)

    // A free-path proof can certify every edge without computing the partition.
    val labelsValid = RevInt(state, 0)

    // Matches a paused pruning pass so undo rolls it back and discards stale cuts.
    val pauseEpoch = RevInt(state, 0)

    // Each component labelled by its minimum node id.
    val sccId = RevIntArray(state, total, -1)

    // Each variable's domain at its last fire, the delta base; current ⊆ domRef holds forward.
    val domRef = Array(n) { RevRef<IntDomain?>(state, null) }
}

// Reusable DFS stacks and O(1)-reset visit stamps for `reginTryAugment`.
internal class ReginAugmentScratch(numVars: Int, numVals: Int) {
    // At most numVars + 1 frames sit on the stack simultaneously (start plus at most one frame per variable).
    val varStack = IntArray(numVars + 1)
    val iterStack = IntArray(numVars + 1)
    val visitedStamp = IntArray(numVals)
    private var stamp = 0

    fun nextStamp(): Int {
        var next = stamp + 1
        if (next == Int.MAX_VALUE) {
            visitedStamp.fill(0)
            next = 1
        }
        stamp = next
        return next
    }
}

// All-different needs every variable matched. On failure it recovers a Hall violator from a free variable.
@Suppress("LongParameterList")
internal fun reginHopcroftKarp(
    n: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    distScratch: IntArray,
    queueScratch: IntArray,
    state: PropagationState? = null,
): Boolean = reginMaximumMatching(n, valuesPerVar, matchVar, matchVal, distScratch, queueScratch, state) == n

// Completes a partial seed in place and returns its maximum cardinality. The final BFS leaves finite
// distances exactly on variables reachable from free variables by alternating paths, Int.MAX_VALUE elsewhere.
// Hopcroft, Karp, "An n^5/2 algorithm for maximum matchings in bipartite graphs", SIAM J. Comput. 2(4),
// 1973, https://doi.org/10.1137/0202019
@Suppress("LongParameterList")
internal fun reginMaximumMatching(
    n: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    distScratch: IntArray,
    queueScratch: IntArray,
    state: PropagationState? = null,
    iterScratch: IntArray? = null,
): Int = ReginMatching(n, valuesPerVar, matchVar, matchVal, distScratch, queueScratch, iterScratch).advance(state)

// The queue doubles as the explicit DFS stack between breadth-first sweeps. An edge is
// consumed only after its work check succeeds, including deep in an augmenting path.
internal class ReginMatching(
    private val n: Int,
    private val rows: Array<IntArray>,
    val matchVar: IntArray,
    val matchVal: IntArray,
    private val distance: IntArray = IntArray(n),
    private val queue: IntArray = IntArray(n),
    private var stack: IntArray? = null,
) {
    private var head = 0
    private var tail = 0
    private var edge = 0
    private var unmatched = 0
    private var found = false
    private var root = -1
    private var depth = -1

    init {
        seed()
    }

    private fun seed() {
        head = 0
        tail = 0
        found = false
        for (i in 0 until n) {
            if (matchVar[i] == -1) {
                distance[i] = 0
                queue[tail++] = i
            } else {
                distance[i] = Int.MAX_VALUE
            }
        }
        unmatched = tail
    }

    fun advance(state: PropagationState?): Int {
        while (true) {
            if (root < 0) {
                breadthFirst(state)
                if (!found) return n - unmatched
                root = 0
            }
            val iter = stack ?: IntArray(n).also { stack = it }
            while (root < n) {
                if (matchVar[root] == -1) augment(state, iter)
                root++
            }
            root = -1
            seed()
        }
    }

    private fun breadthFirst(state: PropagationState?) {
        while (head < tail) {
            val u = queue[head]
            val row = rows[u]
            while (edge < row.size) {
                state?.checkFiniteWork()
                val holder = matchVal[row[edge++]]
                if (holder < 0) {
                    found = true
                } else if (distance[holder] == Int.MAX_VALUE) {
                    distance[holder] = distance[u] + 1
                    queue[tail++] = holder
                }
            }
            head++
            edge = 0
        }
    }

    private fun augment(state: PropagationState?, iter: IntArray) {
        if (depth < 0) {
            depth = 0
            queue[0] = root
            iter[0] = 0
        }
        while (depth >= 0) {
            val u = queue[depth]
            if (iter[depth] == rows[u].size) {
                distance[u] = Int.MAX_VALUE
                depth--
                continue
            }
            state?.checkFiniteWork()
            val holder = matchVal[rows[u][iter[depth]++]]
            if (holder < 0) {
                while (depth >= 0) {
                    val variable = queue[depth]
                    val chosen = rows[variable][iter[depth] - 1]
                    matchVar[variable] = chosen
                    matchVal[chosen] = variable
                    depth--
                }
                return
            }
            if (distance[holder] == distance[u] + 1) {
                depth++
                queue[depth] = holder
                iter[depth] = 0
            }
        }
    }

    // After the last unsuccessful sweep every reached value has a reached holder.
    // The free roots make this set of variables strictly larger than its neighborhood.
    fun hall(vars: IntArray): IntArray = IntArray(tail) { vars[queue[it]] }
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

// Alternating-path DFS from a free variable, on explicit stacks so long chains stay stack-safe. On success the path is
// flipped into the matching: each stacked variable takes the value its cursor last read.
@Suppress("LongParameterList")
internal fun reginTryAugment(
    start: Int,
    valuesPerVar: Array<IntArray>,
    matchVar: IntArray,
    matchVal: IntArray,
    scratch: ReginAugmentScratch,
    stamp: Int,
    state: PropagationState? = null,
): Boolean {
    val varStack = scratch.varStack
    val iterStack = scratch.iterStack
    val visited = scratch.visitedStamp
    var depth = 0
    varStack[0] = start
    iterStack[0] = 0
    while (depth >= 0) {
        val u = varStack[depth]
        val vids = valuesPerVar[u]
        var holder = -1
        var descended = false
        while (!descended && iterStack[depth] < vids.size) {
            state?.checkFiniteWork()
            val vid = vids[iterStack[depth]++]
            if (visited[vid] == stamp) continue
            visited[vid] = stamp
            holder = matchVal[vid]
            if (holder == -1) {
                for (d in depth downTo 0) {
                    val chosen = valuesPerVar[varStack[d]][iterStack[d] - 1]
                    matchVar[varStack[d]] = chosen
                    matchVal[chosen] = varStack[d]
                }
                return true
            }
            descended = true
        }
        if (descended) {
            depth++
            varStack[depth] = holder
            iterStack[depth] = 0
        } else {
            depth--
        }
    }
    return false
}

internal class ReginTarjanScratch(capacity: Int) {
    val sccId = IntArray(capacity)
    val components = StrongComponentScratch(capacity)
    var count: Int = 0
}

private fun PropagationState.tarjanScratch(total: Int): ReginTarjanScratch {
    if (total > REGIN_RETAINED_TARJAN_NODES) return ReginTarjanScratch(total)
    val current = reginTarjanScratch
    if (current != null && current.sccId.size >= total) return current
    val capacity = maxOf(total, (current?.sccId?.size ?: 0) * 2).coerceAtMost(REGIN_RETAINED_TARJAN_NODES)
    return ReginTarjanScratch(capacity).also { reginTarjanScratch = it }
}

// The first total labels belong to the caller until the next traversal on this state.
internal fun PropagationState.reginTarjanComponents(adj: Array<IntArrayList>, total: Int): ReginTarjanScratch {
    val scratch = tarjanScratch(total)
    scratch.count = labelStrongComponents(adj, total, scratch.components, scratch.sccId, root = {
        finiteWork.check()
    }) { it }
    return scratch
}

// The first total labels belong to the caller until the next traversal on this state.
internal fun PropagationState.reginTarjanScc(adj: Array<IntArrayList>, total: Int): IntArray =
    reginTarjanComponents(adj, total).sccId
