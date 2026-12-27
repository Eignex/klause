package com.eignex.klause.bnb

// Each mutable participant holds its own prefix. A paused LP edit can leave it one step behind
// propagation, and a conflicting LP row remains scoped until the next pop.
internal class BnbPath {
    private val nodes = ArrayList<BnbNode>()
    private val pending = ArrayList<BnbNode>()

    val held: List<BnbNode> get() = nodes
    var sharedNodes: Int = 0
        private set

    inline fun move(
        target: BnbNode,
        keepConflict: Boolean,
        retract: (shared: Int, depth: Int) -> Boolean,
        afterRetraction: () -> Boolean = { true },
        enter: (BnbNode) -> Boolean?,
    ): Boolean? {
        val shared = computePathTransition(nodes, target, pending)
        try {
            val depth = if (shared == 0) 0 else nodes[shared - 1].depth
            if (!retract(shared, depth)) {
                sharedNodes = nodes.size
                return null
            }
            while (nodes.size > shared) nodes.removeAt(nodes.lastIndex)
            sharedNodes = shared
            if (!afterRetraction()) return null
            for (i in pending.lastIndex downTo 0) {
                val step = pending[i]
                val applied = enter(step) ?: return null
                if (applied || keepConflict) nodes.add(step)
                if (!applied) return false
            }
            return true
        } finally {
            pending.clear()
        }
    }

    fun retainRoot() {
        while (nodes.isNotEmpty() && nodes.last().depth > 0) nodes.removeAt(nodes.lastIndex)
        sharedNodes = nodes.size
    }

    fun clear() {
        nodes.clear()
        pending.clear()
        sharedNodes = 0
    }
}
