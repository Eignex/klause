package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.ceilDivOrNull
import com.eignex.klause.util.numeric.floorDivOrNull
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

// A setter that moves a side past the opposite one records `crossed` instead of storing a crossed pair.
@InternalKlauseApi
interface IntervalBounds {
    val crossed: Boolean
    fun loOpen(i: Int): Boolean
    fun hiOpen(i: Int): Boolean
    fun loVal(i: Int): Long
    fun hiVal(i: Int): Long
    fun setLo(i: Int, v: Long)
    fun setHi(i: Int, v: Long)
}

// Moves one side inward to `value`; false when the side is already as tight.
@InternalKlauseApi
fun IntervalBounds.tighten(i: Int, upper: Boolean, value: Long): Boolean {
    if (upper) {
        if (!hiOpen(i) && value >= hiVal(i)) return false
        setHi(i, value)
    } else {
        if (!loOpen(i) && value <= loVal(i)) return false
        setLo(i, value)
    }
    return true
}

// Propagates `Σ (sign·coeffs(k))·vars(k) ≤ sign·bound`; overflow aborts the row.
@Suppress("ReturnCount", "LoopWithTooManyJumpStatements")
@InternalKlauseApi
fun propagateRow(
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    sign: Long,
    b: IntervalBounds,
    visit: (() -> Boolean)? = null,
): Boolean {
    var changed = false
    try {
        val effBound = mulExact(sign, bound)
        var minActivity = 0L
        var numInf = 0
        var infIdx = -1
        for (idx in coeffs.indices) {
            if (visit != null && !visit()) return false
            val a = mulExact(sign, coeffs[idx])
            if (a == 0L) continue
            val v = vars[idx]
            if (if (a > 0L) b.loOpen(v) else b.hiOpen(v)) {
                numInf++
                infIdx = idx
                if (numInf > 1) return false
            } else {
                minActivity = addExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))
            }
        }
        for (idx in coeffs.indices) {
            if (visit != null && !visit()) break
            // A collapsed pair is tighter than the rows imply, so nothing may be derived off it.
            if (b.crossed) break
            val a = mulExact(sign, coeffs[idx])
            if (a == 0L) continue
            val v = vars[idx]
            val restMin = when {
                numInf == 0 -> subExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))

                infIdx == idx -> minActivity

                else -> continue
            }
            val num = subExact(effBound, restMin)
            val cand = (if (a > 0L) floorDivOrNull(num, a) else ceilDivOrNull(num, a)) ?: continue
            if (b.tighten(v, a > 0L, cand)) changed = true
        }
    } catch (_: CheckedLongOverflowException) {
        // Earlier tightenings remain valid and can require another pass over dependent rows.
    }
    return changed
}

// An unbounded term, or activity past 64 bits, leaves the row possible.
@Suppress("ReturnCount")
@InternalKlauseApi
fun rowRefuted(
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    sign: Long,
    b: IntervalBounds,
    visit: (() -> Boolean)? = null,
): Boolean = try {
    var minActivity = 0L
    for (idx in coeffs.indices) {
        if (visit != null && !visit()) return false
        val a = mulExact(sign, coeffs[idx])
        if (a == 0L) continue
        val v = vars[idx]
        if (if (a > 0L) b.loOpen(v) else b.hiOpen(v)) return false
        minActivity = addExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))
    }
    minActivity > mulExact(sign, bound)
} catch (_: CheckedLongOverflowException) {
    false
}
