package com.eignex.klause.factor.global.internals

import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// Reverse reachability marks exactly the nodes that can reach a free value. A forward
// walk from any other node stays outside that set, so its marks can share the bitmap.
internal class ReginReachability(private val n: Int, total: Int) {
    private val seen = BooleanArray(total)
    private val queue = IntArray(total)

    inline fun markFreePaths(reverse: Array<IntArrayList>, free: (Int) -> Boolean) {
        var tail = 0
        for (node in n until seen.size) {
            if (!free(node - n)) continue
            seen[node] = true
            queue[tail++] = node
        }
        visit(reverse, tail)
    }

    operator fun get(node: Int): Boolean = seen[node]

    fun hall(start: Int, adj: Array<IntArrayList>, vars: IntArray? = null): IntArray {
        check(!seen[start])
        queue[0] = start
        seen[start] = true
        val end = visit(adj, 1)
        var size = 0
        for (i in 0 until end) {
            val node = queue[i]
            seen[node] = false
            if (node < n) queue[size++] = vars?.get(node) ?: node
        }
        return queue.copyOf(size)
    }

    private fun visit(edges: Array<IntArrayList>, initial: Int): Int {
        var head = 0
        var tail = initial
        while (head < tail) {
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

// Prunes the edges one pass finds unsupported. Every value of a strong component reaches the same variables, so a
// component has one Hall set and one reason.
internal class ReginHallCuts(
    private val state: PropagationState,
    private val inc: ReginIncrementalState,
    private val reach: ReginReachability,
    private val adj: Array<IntArrayList>,
    private val premises: IntArray,
    private val mirror: ReginDeletionMirror?,
    private val affineReason: ((PropagationState, IntArray) -> IntArray?)?,
) {
    private val halls = MutableIntObjectMap<IntArray>()
    private val reasons = MutableIntObjectMap<IntArray>()

    // Removes `value`, node `node` of `component`, from variable `i`: null, or the variables in conflict.
    fun exclude(i: Int, value: Long, node: Int, component: Int): IntArray? {
        val hall = halls.getOrPut(component) { reach.hall(node, adj, inc.hallVars) }
        val cached = reasons.getOrPut(component) {
            val ant = if (affineReason == null) hallReason(state, hall, premises) else affineReason.invoke(state, hall)
            ant ?: ROOT_HALL_REASON
        }
        val reason = if (cached === ROOT_HALL_REASON) null else cached
        val held = state.excludeIntValue(inc.vars[i], value, reason) && mirror?.remove(i, value, reason) != false
        return if (held) null else hall + inc.hallVars[i]
    }
}
