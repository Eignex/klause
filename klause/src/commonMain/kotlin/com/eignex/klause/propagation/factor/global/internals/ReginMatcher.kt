package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.RETAINED_AFFINE_GRAPH_NODES
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_MATCHING_ENTRIES
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_MATCHING_NODES
import com.eignex.klause.factor.global.internals.REGIN_RETAINED_TARJAN_NODES
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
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
// `Inverse`). Returns null after pruning, or the conflict descriptor on infeasibility.
//
// Régin, "A filtering algorithm for constraints of difference in CSPs", AAAI 1994,
// https://mlanthology.org/aaai/1994/regin1994aaai-filtering
//
// Reachability walks the reverse graph from free values: a free value is a sink in the forward orientation,
// so a forward walk would reach nothing and wrongly prune every slack edge.
//
// Antecedents come from `hallReason` over the sharp Hall set, citing bounds and holes as
// `collectHoleAndBoundAntecedents` does, so learned clauses stay sound under holes.
@Suppress("LongParameterList")
internal fun reginFilter(
    state: PropagationState,
    filteredVars: IntArray,
    exceptSet: LongHashSet,
    cache: ReginCache,
    premises: IntArray = emptyIntArray(),
    tag: Int = 0,
    mirror: ReginDeletionMirror? = null,
    fixedExcluded: Boolean = false,
): AllDifferentConflict? {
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
    val hall = reginIncremental(state, filteredVars, cache, premises, mirror, fixedExcluded)
    return hall?.let(AllDifferentConflict::Hall)
}

internal interface ReginValueIndex {
    val size: Int
    fun idFor(row: Int, source: Long): Int
    fun findId(row: Int, source: Long): Int
    fun sourceValueForRowOrNull(row: Int, vid: Int): Long? = null
}

// Excepted values have private nodes per position. No other row can compete for them.
internal class ExceptValueIndex(private val except: LongHashSet) : ReginValueIndex {
    private val shared = ValueIds()
    private val privateIds = MutableIntObjectMap<MutableLongIntMap>()
    override val size: Int get() = shared.valueOfId.size

    override fun findId(row: Int, source: Long): Int {
        if (source !in except) return shared.find(source)
        return privateIds[row]?.getOrDefault(source, -1) ?: -1
    }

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

    override fun sourceValueForRowOrNull(row: Int, vid: Int): Long? {
        val raw = shared.valueOfId[vid]
        if (raw !in except) return raw
        return if (privateIds[row]?.getOrDefault(raw, -1) == vid) raw else null
    }
}

internal class ReginCache(
    private val index: ReginValueIndex? = null,
    val affineReason: ((PropagationState, IntArray) -> IntArray?)? = null,
) {
    private val ids = ValueIds()
    private var compactInitialized = false
    private val size: Int get() = index?.size ?: ids.valueOfId.size

    fun idFor(row: Int, value: Long): Int = index?.idFor(row, value) ?: ids.idFor(value)

    fun findId(row: Int, value: Long): Int = index?.findId(row, value) ?: ids.find(value)

    fun sourceValueForRowOrNull(row: Int, vid: Int): Long? =
        if (index == null) ids.valueOfId[vid] else index.sourceValueForRowOrNull(row, vid)

    private fun ensureCompactIds(state: PropagationState, vars: IntArray) {
        if (index != null || compactInitialized || vars.isEmpty()) return
        compactInitialized = true
        var lo = Long.MAX_VALUE
        var hi = Long.MIN_VALUE
        for (v in vars) {
            val root = state.rootDomains[v]
            if (root.min < lo) lo = root.min
            if (root.max > hi) hi = root.max
        }
        ids.initCompact(lo, hi)
    }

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
        ensureCompactIds(state, vars)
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

    fun existingIncremental(vars: IntArray): ReginIncrementalState? {
        val cur = inc ?: return null
        if (cur.valid.value == 0) return null
        if (cur.vars !== vars && !cur.vars.contentEquals(vars)) return null
        return cur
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

    // Counts direct GAC fixpoint proofs in `tryFastFixpoint` / `tryFastWordPermutation` (skips row build & Tarjan).
    internal var fastPathHits: Long = 0L

    private var wordMapCap: Int = -1
    private var cachedWordMap: ReginWordMap? = null

    // Maps `n <= 64` registered value ids into a single 64-bit word regardless of discovery order, or null when
    // the value universe spans more than 64 integers or uses a custom value index.
    internal fun wordMapOrNull(n: Int): ReginWordMap? {
        if (index != null || n <= 0 || n > Long.SIZE_BITS || ids.valueOfId.size < n) return null
        if (wordMapCap != n) {
            wordMapCap = n
            cachedWordMap = buildWordMap(n)
        }
        return cachedWordMap
    }

    private fun buildWordMap(n: Int): ReginWordMap? {
        var lo = ids.valueOfId[0]
        var hi = lo
        for (vid in 1 until n) {
            val v = ids.valueOfId[vid]
            if (v < lo) lo = v
            if (v > hi) hi = v
        }
        if ((hi - lo) !in 0L..63L) return null
        val bitToVid = IntArray(Long.SIZE_BITS) { -1 }
        val vidToBit = IntArray(n)
        var validBits = 0L
        for (vid in 0 until n) {
            val bit = (ids.valueOfId[vid] - lo).toInt()
            bitToVid[bit] = vid
            vidToBit[vid] = bit
            validBits = validBits or (1L shl bit)
        }
        return ReginWordMap(lo, validBits, bitToVid, vidToBit)
    }

    // The conflict of the latest propagate failure, read right after by the analyzer. It lives in the
    // per-session cache, not the factor, so workers sharing one Problem never read another session's reason.
    var conflict: AllDifferentConflict? = null
}

internal class ReginWordMap(
    val base: Long,
    val validBits: Long,
    val bitToVid: IntArray,
    val vidToBit: IntArray,
)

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
        val unlimited = state.workLimit == Long.MAX_VALUE
        while (row < vars.size) {
            val domain = domains[row]
            if (values[row].isEmpty()) {
                val span = domain.values
                if (unlimited && span.size <= Long.SIZE_BITS) {
                    val count = span.size
                    state.finiteWork.check(count)
                    val ids = IntArray(count)
                    var idx = 0
                    val r = row
                    span.forEachValue { v -> ids[idx++] = cache.idFor(r, v) }
                    state.work += count.toLong()
                    values[r] = ids
                    row = r + 1
                    continue
                }
                values[row] = IntArray(span.size)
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
