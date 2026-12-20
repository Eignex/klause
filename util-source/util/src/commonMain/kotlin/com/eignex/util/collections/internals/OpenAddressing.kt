package com.eignex.util.collections.internals

// The largest positive power-of-two table has 2^30 slots and must stay at most half full.
private const val MAX_ENTRIES = 1 shl 29

internal fun checkTableInsertion(size: Int) {
    check(size < MAX_ENTRIES) { "Entry count exceeds the supported table range" }
}

/** Next power-of-two capacity that keeps the load factor ≤ 0.5 for [initialCapacity] entries. */
internal fun openAddressingCapacity(initialCapacity: Int): Int {
    require(initialCapacity in 0..MAX_ENTRIES) { "Entry count exceeds the supported table range" }
    var cap = 8
    while (cap < initialCapacity * 2) cap *= 2
    return cap
}

/**
 * Whether an entry at `j` remains reachable with a hole at `i`: its home must lie
 * cyclically within `(i, j]`. Otherwise it must shift into the hole.
 */
internal fun mustStayDuringShift(home: Int, i: Int, j: Int): Boolean =
    if (i <= j) home > i && home <= j else home > i || home <= j
