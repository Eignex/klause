package com.eignex.util.arrays

/**
 * Indices in `0 until n` ordered by integer [key], with ties ordered by index and no boxing.
 */
inline fun argsortByIntKey(n: Int, key: (Int) -> Int): IntArray {
    val packed = LongArray(n) { (key(it).toLong() shl 32) or (it.toLong() and 0xFFFFFFFFL) }
    packed.sort()
    return IntArray(n) { (packed[it] and 0xFFFFFFFFL).toInt() }
}

/**
 * Stable, boxing-free argsort of `0 until n`.
 * [compare] returns negative when its first index sorts before the second; ties retain index order.
 */
inline fun argsortBy(n: Int, compare: (Int, Int) -> Int): IntArray =
    argsortIndices(n, IntArray(n), null, compare)

/**
 * Stable argsort using distinct caller-owned [order] and [scratch] buffers of at least [n] entries.
 * Returns whichever buffer holds the result; consume only its first [n] entries. Both buffers may
 * be modified. No result copy is made, and entries at or beyond [n] are left unchanged.
 */
inline fun argsortBy(n: Int, order: IntArray, scratch: IntArray, compare: (Int, Int) -> Int): IntArray {
    require(n >= 0 && n <= order.size && n <= scratch.size)
    require(order !== scratch)
    return argsortIndices(n, order, scratch, compare)
}

@PublishedApi
internal inline fun argsortIndices(
    n: Int,
    order: IntArray,
    scratch: IntArray?,
    compare: (Int, Int) -> Int,
): IntArray {
    var width = 16
    if (n > width) {
        var i = 1
        while (i < n && compare(i - 1, i) <= 0) i++
        if (i == n) {
            for (index in 0 until n) order[index] = index
            return order
        }
    }

    // Build stable runs directly from the indices, allocating scratch only for a merge.
    var start = 0
    while (start < n) {
        val end = start + minOf(width, n - start)
        for (i in start until end) {
            var j = i
            while (j > start && compare(order[j - 1], i) > 0) {
                order[j] = order[j - 1]
                j--
            }
            order[j] = i
        }
        start = end
    }
    if (n <= width) return order

    var src = order
    var dst = scratch ?: IntArray(n)
    while (width < n) {
        var lo = 0
        while (lo < n) {
            val mid = lo + minOf(width, n - lo)
            val hi = mid + minOf(width, n - mid)
            var i = lo
            var j = mid
            var k = lo
            while (i < mid && j < hi) dst[k++] = if (compare(src[i], src[j]) <= 0) src[i++] else src[j++]
            while (i < mid) dst[k++] = src[i++]
            while (j < hi) dst[k++] = src[j++]
            lo = hi
        }
        val tmp = src
        src = dst
        dst = tmp
        width += minOf(width, n - width)
    }
    return src
}
