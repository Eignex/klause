package com.eignex.klause.factor.table

import com.eignex.util.arrays.argsortBy

// The key words of the row-major [tuples] as a set of rows, with the per-cell upper bounds [hi] of a short table.
// Rows are sorted. Short tables tie-break by upper bound and interleave it after each lower bound so an interval cell
// never collides with a point.
internal fun sortedTupleKey(arity: Int, tuples: LongArray, hi: LongArray?): LongArray {
    val numTuples = tuples.size / arity
    val order = argsortBy(numTuples) { r1, r2 ->
        var c = 0
        var d = 0
        while (c < arity && d == 0) {
            val cell1 = r1 * arity + c
            val cell2 = r2 * arity + c
            d = tuples[cell1].compareTo(tuples[cell2])
            if (d == 0 && hi != null) d = hi[cell1].compareTo(hi[cell2])
            c++
        }
        d
    }
    // A flat array write: keying a wide table dominates presolve on table-heavy models.
    val perCell = if (hi == null) 1 else 2
    val words = LongArray(2 + numTuples * arity * perCell)
    words[0] = arity.toLong()
    words[1] = numTuples.toLong()
    var w = 2
    for (r in order) {
        for (cell in r * arity until (r + 1) * arity) {
            words[w++] = tuples[cell]
            if (hi != null) words[w++] = hi[cell]
        }
    }
    return words
}
