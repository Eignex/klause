package com.eignex.klause.factor.scheduling

import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList

internal fun packed(kind: Int, a: Int, value: Long): IntArray =
    intArrayOf(kind, a, (value ushr 32).toInt(), value.toInt())

internal fun packed(kind: Int, a: Int, b: Int, value: Long): IntArray =
    intArrayOf(kind, a, b, (value ushr 32).toInt(), value.toInt())

internal fun packed(kind: Int, a: Int, b: Int, x: Long, y: Long): IntArray =
    intArrayOf(kind, a, b, (x ushr 32).toInt(), x.toInt(), (y ushr 32).toInt(), y.toInt())

internal fun unpack(payload: IntArray, at: Int): Long =
    (payload[at].toLong() shl 32) or (payload[at + 1].toLong() and 0xFFFFFFFFL)

// The est-suffix of `set` that maximizes `cap·est + energy`, as its threshold and members.
internal inline fun maxEnvelopeSubset(
    set: IntArray,
    cap: Long,
    est: (Int) -> Long,
    energy: (Int) -> Long,
): Pair<Long, IntArray> {
    val order = argsortBy(set.size) { a, b -> est(set[b]).compareTo(est(set[a])) }
    val sorted = IntArray(set.size) { set[order[it]] }
    var total = 0L
    var best = Long.MIN_VALUE
    var bestEst = 0L
    for (x in sorted) {
        total += energy(x)
        val env = cap * est(x) + total
        if (env > best) {
            best = env
            bestEst = est(x)
        }
    }
    val subset = IntArrayList()
    for (x in sorted) if (est(x) >= bestEst) subset.add(x)
    return bestEst to subset.toIntArray()
}
