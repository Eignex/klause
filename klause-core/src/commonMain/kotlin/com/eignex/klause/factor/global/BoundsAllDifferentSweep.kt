package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongHashSet

@InternalKlauseApi
fun boundsRangeFits(lo: LongArray, hi: LongArray): Boolean {
    val lower = lo.minOrNull() ?: return true
    val upper = hi.maxOrNull() ?: return true
    // Endpoint sentinels and interval capacities must fit in both sweep orientations.
    if (lower < Long.MIN_VALUE + 3 || upper > Long.MAX_VALUE - 3) return false
    if (lower < 0L && upper > Long.MAX_VALUE + lower) return false
    return upper - lower <= Long.MAX_VALUE - 6
}

// Endpoint sentinels and interval capacities must fit signed words in both sweep orientations.
// Outside that range, keep the bounds unchanged while still rejecting duplicate fixed values.
@InternalKlauseApi
fun computeBoundsAllDifferent(lo: LongArray, hi: LongArray, newLo: LongArray, newHi: LongArray): Boolean {
    val n = lo.size
    lo.copyInto(newLo)
    hi.copyInto(newHi)
    if (n < 2) return true
    if (!boundsRangeFits(lo, hi)) {
        val fixed = LongHashSet()
        return lo.indices.none { lo[it] == hi[it] && !fixed.add(lo[it]) }
    }
    return runBoundsSweeps(lo, hi, newLo, newHi, vars = null, checkWork = null) == null
}

@InternalKlauseApi
fun runBoundsSweeps(
    lo: LongArray,
    hi: LongArray,
    newLo: LongArray,
    newHi: LongArray,
    vars: IntArray?,
    checkWork: (() -> Unit)?,
): IntArray? {
    val sweep = BoundsSweep(lo.size, vars, checkWork)
    val byMin = argsortBy(lo.size) { a, b -> lo[a].compareTo(lo[b]) }
    val byMax = argsortBy(hi.size) { a, b -> hi[a].compareTo(hi[b]) }
    val firstConflict = sweep.raiseMins(lo, hi, newLo, byMin, byMax)
    if (firstConflict != null) return firstConflict
    val n = lo.size
    val negLo = LongArray(n) { -hi[it] }
    val negHi = LongArray(n) { -lo[it] }
    val negNewLo = negLo.copyOf()
    reverseBoundsOrder(byMax, hi)
    reverseBoundsOrder(byMin, lo)
    val secondConflict = sweep.raiseMins(negLo, negHi, negNewLo, byMax, byMin)
    if (secondConflict != null) return secondConflict
    for (i in 0 until n) newHi[i] = -negNewLo[i]
    return null
}

// Negation reverses the bound order, but ties must keep their input order for conflict recovery.
private fun reverseBoundsOrder(order: IntArray, values: LongArray) {
    order.reverse()
    var start = 0
    while (start < order.size) {
        var end = start + 1
        while (end < order.size && values[order[end]] == values[order[start]]) end++
        if (end > start + 1) order.reverse(start, end)
        start = end
    }
}

private class BoundsSweep(n: Int, val vars: IntArray?, val checkWork: (() -> Unit)?) {
    val bounds = LongArray(2 * n + 2)
    val minrank = IntArray(n)
    val maxrank = IntArray(n)
    // Mirroring maps each endpoint x to 1 - x, so both passes have the same number of intervals.
    var predecessors: IntArray? = null
    var capacities: LongArray? = null
    var hallLinks: IntArray? = null
}

private fun BoundsSweep.raiseMins(
    lo: LongArray,
    hi: LongArray,
    outLo: LongArray,
    minsorted: IntArray,
    maxsorted: IntArray,
): IntArray? {
    val n = lo.size

    // `bounds` holds the distinct interval endpoints (values, Long); `minrank`/`maxrank` index into
    // it, and `t`/`h` are union-find pointer chains over those indices — all small Ints.
    var nb = 0
    var i = 0
    var j = 0
    while (i < n || j < n) {
        checkWork?.invoke()
        val nextMin = if (i < n) lo[minsorted[i]] else Long.MAX_VALUE
        val nextMax = if (j < n) hi[maxsorted[j]] + 1 else Long.MAX_VALUE
        val takeMin = nextMin <= nextMax
        val value = if (takeMin) nextMin else nextMax
        if (nb == 0 || value != bounds[nb]) {
            nb++
            bounds[nb] = value
        }
        if (takeMin) {
            minrank[minsorted[i]] = nb
            i++
        } else {
            maxrank[maxsorted[j]] = nb
            j++
        }
    }
    bounds[0] = bounds[1] - 2
    bounds[nb + 1] = bounds[nb] + 2

    val t = predecessors ?: IntArray(nb + 2).also { predecessors = it }
    // A wide interval can contain more values than fit in an Int.
    val d = capacities ?: LongArray(nb + 2).also { capacities = it }
    val h = hallLinks ?: IntArray(nb + 2).also { hallLinks = it }
    for (k in 1..nb + 1) {
        checkWork?.invoke()
        t[k] = k - 1
        h[k] = k - 1
        d[k] = bounds[k] - bounds[k - 1]
    }
    for (v in maxsorted) {
        checkWork?.invoke()
        val x = minrank[v]
        val y = maxrank[v]
        var z = pathmax(t, x + 1)
        val jj = t[z]
        if (--d[z] == 0L) {
            t[z] = z + 1
            z = pathmax(t, t[z])
            t[z] = jj
        }
        pathset(t, x + 1, z, z)
        if (d[z] < bounds[z] - bounds[y]) {
            return if (vars == null) {
                emptyIntArray()
            } else {
                recoverOverfullConflict(lo, hi, vars, minsorted, hi[v], checkWork)
            }
        }
        if (h[x] > x) {
            val w = pathmax(h, h[x])
            if (bounds[w] > outLo[v]) outLo[v] = bounds[w]
            pathset(h, x, w, w)
        }
        if (d[z] == bounds[z] - bounds[y]) {
            pathset(h, h[y], jj - 1, y)
            h[y] = jj - 1
        }
    }
    return null
}

// Reverse-scans variables sorted by lower bound to recover the narrowest overfull Hall interval ending at `upper`.
private fun recoverOverfullConflict(
    lo: LongArray,
    hi: LongArray,
    vars: IntArray,
    minsorted: IntArray,
    upper: Long,
    checkWork: (() -> Unit)?,
): IntArray {
    val n = vars.size
    val collected = IntArray(n)
    var count = 0
    for (k in n - 1 downTo 0) {
        checkWork?.invoke()
        val u = minsorted[k]
        if (hi[u] > upper) continue
        collected[count++] = vars[u]
        if (exceedsSpan(count, lo[u], upper)) return collected.copyOf(count)
    }
    return vars
}

private fun exceedsSpan(count: Int, lo: Long, hi: Long): Boolean {
    if (count <= 1 || lo > hi) return false
    if (lo < 0L && hi > Long.MAX_VALUE + lo) return false
    return count.toLong() - 1L > hi - lo
}

private fun pathmax(t: IntArray, start: Int): Int {
    var i = start
    while (i < t.size && t[i] > i) i = t[i]
    return i
}

private fun pathset(t: IntArray, start: Int, end: Int, to: Int) {
    var i = start
    var k = i
    while (k != end) {
        k = t[i]
        t[i] = to
        i = k
    }
}
