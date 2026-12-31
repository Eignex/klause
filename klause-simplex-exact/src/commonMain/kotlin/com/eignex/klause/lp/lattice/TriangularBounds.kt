package com.eignex.klause.lp.lattice

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

// `null` where the sweep derives no bound, as for a column that pivots in no row.
@InternalKlauseApi
class TriangularBounds(
    val lo: Array<BigInt?>,
    val hi: Array<BigInt?>,
)

// In a lower-triangular `h` each row's pivot is its last column, so sweeping top to bottom bounds each pivot from
// `h(i, p)·y_p ∈ [rowLo(i) − maxRest, rowHi(i) − minRest]` over the already-bounded earlier columns, rounding inward.
@InternalKlauseApi
fun triangularBounds(
    h: List<SparseIntRow>,
    cols: Int,
    rowLo: Array<BigInt?>,
    rowHi: Array<BigInt?>,
): TriangularBounds {
    val lo = arrayOfNulls<BigInt>(cols)
    val hi = arrayOfNulls<BigInt>(cols)
    for (i in h.indices) {
        val row = h[i]
        val pivot = row.trail
        if (pivot < 0 || pivot >= cols) continue
        if (lo[pivot] != null || hi[pivot] != null) continue // a later row must not overwrite the bound

        row.boundTerm(row.index.lastIndex, rowLo[i], rowHi[i], lo, hi) { newLo, newHi ->
            lo[pivot] = newLo
            hi[pivot] = newHi
        }
    }
    return TriangularBounds(lo, hi)
}

// The bounds that `rowLo ≤ row ≤ rowHi` puts on the column of its term [term] while the other columns stay in
// `lo`..`hi`, rounded inward. A side is null when it is open.
@InternalKlauseApi
inline fun SparseIntRow.boundTerm(
    term: Int,
    rowLo: BigInt?,
    rowHi: BigInt?,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    bound: (BigInt?, BigInt?) -> Unit,
) {
    var restMin: BigInt? = BIG_ZERO
    var restMax: BigInt? = BIG_ZERO
    for (other in index.indices) {
        if (other == term) continue
        val column = index[other]
        val coefficient = value[other]
        val positive = coefficient > BIG_ZERO
        val low = if (positive) lo[column] else hi[column]
        val high = if (positive) hi[column] else lo[column]
        restMin = if (restMin == null || low == null) null else restMin + coefficient * low
        restMax = if (restMax == null || high == null) null else restMax + coefficient * high
    }
    val most = restMin?.let { rowHi?.minus(it) }
    val least = restMax?.let { rowLo?.minus(it) }
    val divisor = value[term]
    // Dividing by a negative coefficient exchanges the two sides.
    val positive = divisor > BIG_ZERO
    bound(
        (if (positive) least else most)?.let { ceilDiv(it, divisor) },
        (if (positive) most else least)?.let { floorDiv(it, divisor) },
    )
}
