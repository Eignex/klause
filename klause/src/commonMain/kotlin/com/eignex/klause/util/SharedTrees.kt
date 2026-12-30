package com.eignex.klause.util

// Hashes a tree node from its own label and the hashes, or the keys, of its parts.
internal fun treeHash(label: Int, parts: List<Any>): Int =
    31 * parts.fold(label) { hash, part -> 31 * hash + part.hashCode() } + parts.size

// Compares two trees on an explicit stack, each pair of shared parts once.
internal inline fun <N : Any> treesEqual(
    left: N,
    right: N,
    step: () -> Unit,
    children: (N) -> List<N>,
    sameNode: (N, N) -> Boolean,
): Boolean {
    val pending = ArrayDeque<Pair<N, N>>()
    val seen = HashSet<IdentityPair>()
    pending.addLast(left to right)
    while (pending.isNotEmpty()) {
        step()
        val (a, b) = pending.removeLast()
        if (a === b || !seen.add(IdentityPair(a, b))) continue
        if (!sameNode(a, b)) return false
        val parts = children(a)
        val others = children(b)
        if (parts.size != others.size) return false
        for (index in parts.indices.reversed()) pending.addLast(parts[index] to others[index])
    }
    return true
}
