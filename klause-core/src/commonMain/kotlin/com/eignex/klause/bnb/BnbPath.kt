package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi

// Each mutable participant holds its own prefix. A paused LP edit can leave it one step behind
// propagation, and a conflicting LP row remains scoped until the next pop.
@InternalKlauseApi
class BnbPath {
    val nodes = ArrayList<BnbNode>()
    val pending = ArrayList<BnbNode>()

    val held: List<BnbNode> get() = nodes
    var sharedNodes: Int = 0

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

    fun clear() {
        nodes.clear()
        pending.clear()
        sharedNodes = 0
    }
}

// Populates `pendingSteps` with the nodes strictly below the lowest common ancestor of `currentPath`
// and `target` in bottom-up order (target at index 0), and returns the number of shared prefix nodes
// in `currentPath`. Runs in O(distance to LCA) on canonical-depth trees without allocating.
@Suppress("ReturnCount")
@InternalKlauseApi
fun computePathTransition(
    currentPath: List<BnbNode>,
    target: BnbNode,
    pendingSteps: ArrayList<BnbNode>,
): Int {
    pendingSteps.clear()
    val currentSize = currentPath.size
    if (currentSize == 0) {
        collectToRoot(target, pendingSteps)
        return 0
    }
    val last = currentPath[currentSize - 1]
    if (target === last) return currentSize
    if (target.parent === last) {
        pendingSteps.add(target)
        return currentSize
    }
    if (last.depth == currentSize - 1) {
        val shared = walkUpToSharedPrefix(currentPath, target, pendingSteps)
        if (shared >= 0) return shared
    }
    pendingSteps.clear()
    val targetPath = target.pathFromRoot()
    var shared = 0
    val maxCommon = minOf(currentSize, targetPath.size)
    while (shared < maxCommon && currentPath[shared] === targetPath[shared]) {
        shared++
    }
    for (i in targetPath.lastIndex downTo shared) {
        pendingSteps.add(targetPath[i])
    }
    return shared
}

internal fun collectToRoot(target: BnbNode, out: ArrayList<BnbNode>) {
    var cursor: BnbNode? = target
    while (cursor != null) {
        out.add(cursor)
        cursor = cursor.parent
    }
}

private fun BnbNode.hasCanonicalDepth(): Boolean {
    val p = parent
    return if (p == null) depth == 0 else depth == p.depth + 1
}

// Walks from `target` up to its LCA with `currentPath` (assumed canonical depth 0..size-1).
// Returns the shared prefix length, or -1 if a non-canonical depth is encountered.
@Suppress("ReturnCount")
private fun walkUpToSharedPrefix(
    currentPath: List<BnbNode>,
    target: BnbNode,
    pendingSteps: ArrayList<BnbNode>,
): Int {
    val currentSize = currentPath.size
    var cursor: BnbNode? = target
    while (cursor != null && cursor.depth >= currentSize) {
        if (!cursor.hasCanonicalDepth()) return -1
        pendingSteps.add(cursor)
        cursor = cursor.parent
    }
    while (cursor != null) {
        val idx = cursor.depth
        if (idx in 0 until currentSize && currentPath[idx] === cursor) {
            return idx + 1
        }
        if (!cursor.hasCanonicalDepth()) return -1
        pendingSteps.add(cursor)
        cursor = cursor.parent
    }
    return 0
}
