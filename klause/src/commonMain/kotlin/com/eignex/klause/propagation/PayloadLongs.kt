package com.eignex.klause.propagation

// 64-bit values in a lazy reason payload: each takes two words, high word first.

internal fun longAt(payload: IntArray, at: Int): Long =
    (payload[at].toLong() shl Int.SIZE_BITS) or (payload[at + 1].toLong() and 0xFFFFFFFFL)

internal fun putLong(out: IntArray, at: Int, value: Long) {
    out[at] = (value ushr Int.SIZE_BITS).toInt()
    out[at + 1] = value.toInt()
}

internal fun packed(kind: Int, a: Int, value: Long): IntArray =
    intArrayOf(kind, a, (value ushr 32).toInt(), value.toInt())

internal fun packed(kind: Int, a: Int, b: Int, value: Long): IntArray =
    intArrayOf(kind, a, b, (value ushr 32).toInt(), value.toInt())

internal fun packed(kind: Int, a: Int, b: Int, x: Long, y: Long): IntArray =
    intArrayOf(kind, a, b, (x ushr 32).toInt(), x.toInt(), (y ushr 32).toInt(), y.toInt())

internal fun packed(kind: Int, a: Int, x: Long, y: Long, z: Long): IntArray =
    intArrayOf(kind, a, (x ushr 32).toInt(), x.toInt(), (y ushr 32).toInt(), y.toInt(), (z ushr 32).toInt(), z.toInt())

// `kind` followed by `count` values, read back with [packedLongCount] and [packedLong].
internal inline fun packedLongs(kind: Int, count: Int, value: (Int) -> Long): IntArray {
    val out = IntArray(1 + 2 * count)
    out[0] = kind
    for (k in 0 until count) putLong(out, 1 + 2 * k, value(k))
    return out
}

internal fun packedLongCount(payload: IntArray): Int = (payload.size - 1) / 2

internal fun packedLong(payload: IntArray, k: Int): Long = longAt(payload, 1 + 2 * k)
