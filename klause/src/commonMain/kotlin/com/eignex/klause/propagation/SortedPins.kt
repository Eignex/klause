package com.eignex.klause.propagation

// Edits and views of the parallel arrays, sorted by key, that hold pins and deduced restrictions.

internal fun IntArray.inserted(at: Int, value: Int): IntArray {
    val out = copyOf(size + 1)
    copyInto(out, at + 1, at)
    out[at] = value
    return out
}

internal fun LongArray.inserted(at: Int, value: Long): LongArray {
    val out = copyOf(size + 1)
    copyInto(out, at + 1, at)
    out[at] = value
    return out
}

internal fun BooleanArray.inserted(at: Int, value: Boolean): BooleanArray {
    val out = copyOf(size + 1)
    copyInto(out, at + 1, at)
    out[at] = value
    return out
}

internal fun IntArray.removedAt(at: Int): IntArray = copyOf(size - 1).also { copyInto(it, at, at + 1) }

internal fun LongArray.removedAt(at: Int): LongArray = copyOf(size - 1).also { copyInto(it, at, at + 1) }

// Visits the union of two ascending key arrays in order; a key in both is taken from [b].
internal inline fun forEachMerged(a: IntArray, b: IntArray, take: (fromB: Boolean, index: Int) -> Unit) {
    var i = 0
    var j = 0
    while (i < a.size || j < b.size) {
        if (j == b.size || (i < a.size && a[i] < b[j])) {
            take(false, i++)
        } else {
            if (i < a.size && a[i] == b[j]) i++
            take(true, j++)
        }
    }
}

internal inline fun <V> pinMap(keys: IntArray, value: (index: Int) -> V): Map<Int, V> {
    if (keys.isEmpty()) return emptyMap()
    return keys.indices.associateTo(LinkedHashMap<Int, V>(keys.size)) { keys[it] to value(it) }
}
