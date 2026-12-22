package com.eignex.klause.factor.global.internals

import com.eignex.util.collections.IntArrayList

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
