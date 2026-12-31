package com.eignex.klause.lp.lattice

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// Fraction-free elimination (E. H. Bareiss, *Sylvester's Identity and Multistep Integer-Preserving Gaussian
// Elimination*, Math. Comp. 22 (1968), https://doi.org/10.1090/S0025-5718-1968-0226829-0), stripping row content
// after each step as in G. C. Nakos, P. R. Turner and R. M. Williams, *Fraction-free algorithms for linear and
// polynomial equations*, ACM SIGSAM Bulletin 31(3) (1997), https://doi.org/10.1145/271130.271133.
// `pivots` holds each row's leading column, ascending; zero rows are dropped, so `rows` has exactly the rank.
@InternalKlauseApi
class BareissEchelon(
    val rows: List<SparseIntRow>,
    val pivots: IntArray,
    // Index-aligned with `rows`; empty when run on coefficients alone.
    val rhs: Array<BigInt> = emptyArray(),
    // A row reduced to `0 = c` with `c` non-zero; detectable only with right-hand sides.
    val inconsistent: Boolean = false,
    // Rows that reduced to `0 = 0`, ascending; droppable together since no pivot row is among them. Empty when
    // the elimination stopped early, since an unreached row was never shown dependent.
    val dependentRows: IntArray = IntArray(0),
)

@InternalKlauseApi
data class EchelonLimits(val maxRowEntries: Int, val maxTotalEntries: Int, val maxBits: Int)

// Combining rows by `p·rᵢ − f·rₚ` keeps entries integral, and dividing by the row content (right-hand side
// included) keeps them from compounding. Rows that do not meet the pivot are not rescaled as in the plain Bareiss
// sweep, since that rescaling is what turns a sparse sweep dense. The pivot is the sparsest row leading in the
// column, the Markowitz rule for a single candidate column.
@InternalKlauseApi
fun bareissEchelon(
    a: List<SparseIntRow>,
    cols: Int,
    rhsIn: Array<BigInt>? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: EchelonLimits? = null,
): BareissEchelon {
    val m = a.size
    if (m == 0 || cols == 0) return BareissEchelon(emptyList(), IntArray(0))
    val w = a.toMutableList()
    // The right-hand side takes every operation the coefficients take.
    val rhs = rhsIn?.copyOf()
    var entries = a.sumOf { it.index.size.toLong() }
    if (limits != null && (entries > limits.maxTotalEntries || a.any { row ->
            row.index.size > limits.maxRowEntries || row.value.any { it.magnitudeBitLength() > limits.maxBits }
        } || rhs?.any { it.magnitudeBitLength() > limits.maxBits } == true)) {
        return BareissEchelon(emptyList(), IntArray(0))
    }

    // Rows bucketed by their leading column. A row's lead only ever moves right, so sweeping the columns
    // in order visits each bucket once and never has to scan the rows that do not reach the column.
    val byLead = MutableIntObjectMap<IntArrayList>()
    var inconsistent = false
    val dependent = IntArrayList()
    for (i in 0 until m) {
        if (w[i].isZero) {
            if (rhs != null && !rhs[i].isZero()) inconsistent = true else dependent.add(i)
        } else {
            byLead.getOrPut(w[i].lead) { IntArrayList(1) }.add(i)
        }
    }

    val pivots = IntArrayList()
    val kept = ArrayList<SparseIntRow>()
    val keptRhs = ArrayList<BigInt>()
    for (c in 0 until cols) {
        val bucket = byLead[c] ?: continue
        byLead.remove(c)
        // A partial echelon cannot establish rank or which input rows can be dropped together.
        if (cancellation()) return BareissEchelon(emptyList(), IntArray(0))
        val p = sparsestRow(bucket, w)
        val pivotValue = w[p][c]
        for (index in 0 until bucket.size) {
            val q = bucket[index]
            if (q == p) continue
            if (cancellation()) return BareissEchelon(emptyList(), IntArray(0))
            val factor = w[q][c]
            val gcdWords = saturatedMul(bigWords(pivotValue), bigWords(factor))
            cancellation.charge(saturatedMul(LATTICE_WORK_WEIGHT, gcdWords))
            if (gcdWords > 1L && cancellation()) return BareissEchelon(emptyList(), IntArray(0))
            val g = pivotValue.gcd(factor)
            val scaleQ = pivotValue / g
            val scaleP = factor / g
            if (limits != null && (!productFits(w[q], scaleQ, rhs?.get(q), limits.maxBits) ||
                    !productFits(w[p], scaleP, rhs?.get(p), limits.maxBits))) {
                return BareissEchelon(emptyList(), IntArray(0))
            }
            val combined = combine(w[q], scaleQ, w[p], scaleP, cancellation)
                ?: return BareissEchelon(emptyList(), IntArray(0))
            entries += combined.index.size - w[q].index.size
            if (limits != null && (combined.index.size > limits.maxRowEntries || entries > limits.maxTotalEntries)) {
                return BareissEchelon(emptyList(), IntArray(0))
            }
            var combinedRhs = if (rhs == null) BIG_ZERO else scaleQ * rhs[q] - scaleP * rhs[p]
            val content = content(combined, if (rhs == null) null else combinedRhs, cancellation)
                ?: return BareissEchelon(emptyList(), IntArray(0))
            val reduced = if (content == BIG_ONE) combined else divide(combined, content, cancellation)
                ?: return BareissEchelon(emptyList(), IntArray(0))
            if (rhs != null) {
                if (content != BIG_ONE) combinedRhs /= content
                rhs[q] = combinedRhs
            }
            w[q] = reduced
            if (reduced.isZero) {
                if (rhs != null && !rhs[q].isZero()) inconsistent = true else dependent.add(q)
            } else {
                byLead.getOrPut(reduced.lead) { IntArrayList(1) }.add(q)
            }
        }
        pivots.add(c)
        kept.add(w[p])
        if (rhs != null) keptRhs.add(rhs[p])
    }

    dependent.sort()
    return BareissEchelon(kept, pivots.toIntArray(), keptRhs.toTypedArray(), inconsistent, dependent.toIntArray())
}

private fun productFits(row: SparseIntRow, scale: BigInt, rhs: BigInt?, maxBits: Int): Boolean {
    val scaleBits = scale.magnitudeBitLength()
    return row.value.all { it.magnitudeBitLength().toLong() + scaleBits + 1 <= maxBits } &&
        (rhs == null || rhs.magnitudeBitLength().toLong() + scaleBits + 1 <= maxBits)
}

// Ties break by row order so the reduction is reproducible.
private fun sparsestRow(bucket: IntArrayList, w: List<SparseIntRow>): Int {
    var best = bucket[0]
    bucket.forEach { i -> if (w[i].index.size < w[best].index.size) best = i }
    return best
}

private fun combine(
    target: SparseIntRow,
    scaleTarget: BigInt,
    source: SparseIntRow,
    scaleSource: BigInt,
    cancellation: ExecutionControl,
): SparseIntRow? {
    if (cancellation()) return null
    val ti = target.index
    val si = source.index
    val index = IntArray(ti.size + si.size)
    val value = arrayOfNulls<BigInt>(ti.size + si.size)
    val scaleTargetWords = bigWords(scaleTarget)
    val scaleSourceWords = bigWords(scaleSource)
    var t = 0
    var s = 0
    var n = 0
    var pending = 0L
    while (t < ti.size || s < si.size) {
        if (pending >= SUPPORT_WORK_CHUNK) {
            cancellation.charge(saturatedMul(LATTICE_WORK_WEIGHT, pending))
            pending = 0L
            if (cancellation()) return null
        }
        val tc = if (t < ti.size) ti[t] else Int.MAX_VALUE
        val sc = if (s < si.size) si[s] else Int.MAX_VALUE
        val col: Int
        val v: BigInt
        when {
            tc < sc -> {
                col = tc
                val tv = target.value[t]
                v = scaleTarget * tv
                t++
                pending += saturatedMul(scaleTargetWords, bigWords(tv))
            }

            sc < tc -> {
                col = sc
                val sv = source.value[s]
                v = -(scaleSource * sv)
                s++
                pending += saturatedMul(scaleSourceWords, bigWords(sv))
            }

            else -> {
                col = tc
                val tv = target.value[t]
                val sv = source.value[s]
                v = scaleTarget * tv - scaleSource * sv
                t++
                s++
                pending += saturatedMul(scaleTargetWords, bigWords(tv)) +
                    saturatedMul(scaleSourceWords, bigWords(sv))
            }
        }
        if (!v.isZero()) {
            index[n] = col
            value[n] = v
            n++
        }
    }
    cancellation.charge(saturatedMul(LATTICE_WORK_WEIGHT, pending))
    if (cancellation()) return null
    if (n == 0) return SparseIntRow.Zero
    return SparseIntRow(index.copyOf(n), Array(n) { value[it]!! })
}

@InternalKlauseApi
fun bigWords(value: BigInt): Long {
    val bits = value.magnitudeBitLength()
    return if (bits <= Long.SIZE_BITS) 1L else ((bits - 1) / Long.SIZE_BITS + 1).toLong()
}

private fun content(row: SparseIntRow, extra: BigInt?, cancellation: ExecutionControl): BigInt? {
    var g = extra?.abs() ?: BIG_ZERO
    for (v in row.value) {
        val w = bigWords(v)
        if (w > 1L) {
            cancellation.charge(saturatedMul(LATTICE_WORK_WEIGHT, saturatedMul(w, bigWords(g))))
            if (cancellation()) return null
        }
        g = g.gcd(v)
        if (g == BIG_ONE) return BIG_ONE
    }
    return if (g.isZero()) BIG_ONE else g
}

private fun divide(row: SparseIntRow, by: BigInt, cancellation: ExecutionControl): SparseIntRow? {
    val byWords = bigWords(by)
    val values = Array(row.index.size) { i ->
        val v = row.value[i]
        val w = bigWords(v)
        if (w > 1L || byWords > 1L) {
            cancellation.charge(saturatedMul(LATTICE_WORK_WEIGHT, saturatedMul(w, byWords)))
            if (cancellation()) return null
        }
        v / by
    }
    return SparseIntRow(row.index, values)
}
