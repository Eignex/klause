package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal fun resolveSearchClauses(left: IntArray, right: IntArray, pivot: Int): IntArray? {
    if (pivot !in left || pivot xor 1 !in right) return null
    if (pivot xor 1 in left || pivot in right) return null
    val membership = IntHashSet(left.size + right.size)
    val resolved = IntArrayList()
    for (literal in left) {
        if (literal != pivot) {
            if (literal xor 1 in membership) return null
            if (membership.add(literal)) resolved.add(literal)
        }
    }
    for (literal in right) {
        if (literal != (pivot xor 1)) {
            if (literal xor 1 in membership) return null
            if (membership.add(literal)) resolved.add(literal)
        }
    }
    return resolved.toIntArray()
}
