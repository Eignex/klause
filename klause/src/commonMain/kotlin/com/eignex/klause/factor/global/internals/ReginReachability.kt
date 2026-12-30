package com.eignex.klause.factor.global.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap

// Reverse reachability marks exactly the nodes that can reach a free value. A forward
// walk from any other node stays outside that set, so its marks can share the bitmap.
internal class ReginReachability(private val n: Int, total: Int) {
    private val seen = BooleanArray(total)
    private val queue = IntArray(total)

    inline fun markFreePaths(
        reverse: Array<IntArrayList>,
        state: PropagationState? = null,
        free: (Int) -> Boolean,
    ) {
        var tail = 0
        for (node in n until seen.size) {
            if (!free(node - n)) continue
            seen[node] = true
            queue[tail++] = node
        }
        visit(reverse, tail, state)
    }

    operator fun get(node: Int): Boolean = seen[node]

    fun hall(
        start: Int,
        adj: Array<IntArrayList>,
        vars: IntArray? = null,
        state: PropagationState? = null,
    ): IntArray {
        check(!seen[start])
        queue[0] = start
        seen[start] = true
        val end = visit(adj, 1, state)
        var size = 0
        for (i in 0 until end) {
            val node = queue[i]
            seen[node] = false
            if (node < n) queue[size++] = vars?.get(node) ?: node
        }
        return queue.copyOf(size)
    }

    private fun visit(edges: Array<IntArrayList>, initial: Int, state: PropagationState?): Int {
        var head = 0
        var tail = initial
        while (head < tail) {
            state?.finiteWork?.check()
            val neighbors = edges[queue[head++]]
            for (k in 0 until neighbors.size) {
                val next = neighbors[k]
                if (seen[next]) continue
                seen[next] = true
                queue[tail++] = next
            }
        }
        return tail
    }
}

// A null (root-level) Hall reason in a map that holds none.
private val ROOT_HALL_REASON = IntArray(0)

// Prunes unsupported edges in bottom-up SCC topological order. Every cross-SCC edge from a variable is pruned before
// any higher component cites it, so each target SCC's own variables (or the matched holder of a singleton value SCC)
// already form a sharp Hall set in the live state. Component variable slices partition `order`, keeping total Hall
// set construction, explanation work, and retained storage linear across nested chains while remaining resumable
// across finite work grants.
@Suppress("LongParameterList")
internal class ReginHallCuts private constructor(
    val inc: ReginIncrementalState,
    private val cache: ReginCache,
    private val valuesPerVar: Array<IntArray>,
    private val order: IntArray,
    private val compStart: IntArray,
    private val valRank: IntArray?,
    private val dirtyValRank: MutableIntIntMap?,
    private val premises: IntArray,
    private val level: Int,
) {
    private val reasons = MutableIntObjectMap<IntArray>()
    private var varCursor = 0
    private var edgeCursor = 0
    private var expectedDomains: Array<IntDomain?>? = null
    var epoch = 0
    var restoreLabelsValid = 0

    fun captureDomains(state: PropagationState) {
        val vars = inc.vars
        val doms = expectedDomains ?: arrayOfNulls<IntDomain>(vars.size).also { expectedDomains = it }
        for (i in vars.indices) doms[i] = state.intDomains[vars[i]]
    }

    fun holdsDomains(state: PropagationState, vars: IntArray): Boolean {
        if (level != state.currentLevel) return false
        if (inc.vars !== vars && !inc.vars.contentEquals(vars)) return false
        val doms = expectedDomains ?: return false
        for (i in vars.indices) if (doms[i] !== state.intDomains[vars[i]]) return false
        return true
    }

    fun holds(state: PropagationState, vars: IntArray, currentPremises: IntArray): Boolean =
        holdsDomains(state, vars) && premises.contentEquals(currentPremises)

    fun advance(state: PropagationState, mirror: ReginDeletionMirror?): IntArray? {
        val n = inc.n
        while (varCursor < order.size) {
            val i = order[varCursor]
            val row = valuesPerVar[i]
            val matched = inc.matchVar[i]
            val iScc = inc.sccId[i]
            while (edgeCursor < row.size) {
                state.checkFiniteWork()
                val k = edgeCursor
                val vid = row[k]
                if (vid != matched) {
                    val vRank = rankOfVal(vid)
                    if (vRank >= 0 && iScc != inc.sccId[n + vid]) {
                        val value = cache.source(i, k, vid)
                        val conflict = exclude(state, i, value, vid, vRank, mirror)
                        if (conflict != null) return conflict
                    }
                }
                edgeCursor = k + 1
            }
            varCursor++
            edgeCursor = 0
        }
        return null
    }

    private fun rankOfVal(vid: Int): Int =
        valRank?.get(vid) ?: checkNotNull(dirtyValRank).getOrDefault(vid, -1)

    private fun hallOf(vid: Int, vRank: Int): IntArray {
        val start = compStart[vRank]
        val end = compStart[vRank + 1]
        return if (end > start) {
            IntArray(end - start) { idx -> inc.hallVars[order[start + idx]] }
        } else {
            intArrayOf(inc.hallVars[inc.matchVal[vid]])
        }
    }

    private fun exclude(
        state: PropagationState,
        i: Int,
        value: Long,
        vid: Int,
        vRank: Int,
        mirror: ReginDeletionMirror?,
    ): IntArray? {
        val affineReason = cache.affineReason
        val cached = reasons.getOrPut(vRank) {
            val hall = hallOf(vid, vRank)
            val ant = if (affineReason == null) {
                hallReason(state, hall, premises)
            } else {
                state.work += hall.size.toLong()
                affineReason.invoke(state, hall)
            }
            ant ?: ROOT_HALL_REASON
        }
        val reason = if (cached === ROOT_HALL_REASON) null else cached
        val held = state.excludeIntValue(inc.vars[i], value, reason) && mirror?.remove(i, value, reason) != false
        return if (held) null else hallOf(vid, vRank) + inc.hallVars[i]
    }

    companion object {
        @Suppress("LongParameterList")
        fun build(
            state: PropagationState,
            cache: ReginCache,
            inc: ReginIncrementalState,
            valuesPerVar: Array<IntArray>,
            dirtyNodes: IntArrayList?,
            rawRank: IntArray,
            sccCount: Int,
            reached: ReginReachability?,
            premises: IntArray,
        ): ReginHallCuts = if (dirtyNodes == null) {
            buildFull(state, cache, inc, valuesPerVar, rawRank, sccCount, reached, premises)
        } else {
            buildDirty(state, cache, inc, valuesPerVar, dirtyNodes, rawRank, sccCount, premises)
        }

        // Fill each bucket backwards from its exclusive end. Visiting variables in reverse preserves
        // their order and leaves the bucket starts in place, with the final sentinel still at the total.
        private fun prepareOrder(compStart: IntArray): IntArray {
            for (b in 1 until compStart.size) compStart[b] += compStart[b - 1]
            return IntArray(compStart.last())
        }

        // Bucket 0 until sccCount holds variables unreachable from free values in Tarjan completion order;
        // bucket sccCount holds free-reachable variables so they prune only after every Hall component closes.
        @Suppress("LongParameterList")
        private fun buildFull(
            state: PropagationState,
            cache: ReginCache,
            inc: ReginIncrementalState,
            valuesPerVar: Array<IntArray>,
            rawRank: IntArray,
            sccCount: Int,
            reached: ReginReachability?,
            premises: IntArray,
        ): ReginHallCuts {
            val n = inc.n
            val compStart = IntArray(sccCount + 2)
            for (i in 0 until n) {
                val bucket = if (reached != null && reached[i]) sccCount else rawRank[i]
                compStart[bucket]++
            }
            val order = prepareOrder(compStart)
            for (i in n - 1 downTo 0) {
                val bucket = if (reached != null && reached[i]) sccCount else rawRank[i]
                order[--compStart[bucket]] = i
            }
            val valRank = IntArray(inc.valueCap) { vid ->
                val vNode = n + vid
                if (reached != null && reached[vNode]) -1 else rawRank[vNode]
            }
            return ReginHallCuts(
                inc, cache, valuesPerVar, order, compStart, valRank, null, premises, state.currentLevel,
            )
        }

        @Suppress("LongParameterList")
        private fun buildDirty(
            state: PropagationState,
            cache: ReginCache,
            inc: ReginIncrementalState,
            valuesPerVar: Array<IntArray>,
            dirtyNodes: IntArrayList,
            rawRank: IntArray,
            sccCount: Int,
            premises: IntArray,
        ): ReginHallCuts {
            val n = inc.n
            val compStart = IntArray(sccCount + 2)
            val dirtyValRank = MutableIntIntMap()
            for (c in 0 until dirtyNodes.size) {
                val node = dirtyNodes[c]
                if (node < n) {
                    compStart[rawRank[c]]++
                } else {
                    dirtyValRank.put(node - n, rawRank[c])
                }
            }
            val order = prepareOrder(compStart)
            for (c in dirtyNodes.size - 1 downTo 0) {
                val node = dirtyNodes[c]
                if (node < n) order[--compStart[rawRank[c]]] = node
            }
            return ReginHallCuts(
                inc, cache, valuesPerVar, order, compStart, null, dirtyValRank, premises, state.currentLevel,
            )
        }
    }
}
