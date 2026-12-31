package com.eignex.klause.factor

import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.util.rows.columnOrder
import com.eignex.klause.util.rows.mergeColumns
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.plus

internal class CoalescedTerms(val vars: IntArray, val coeffs: LongArray)

internal class WideTerms(val vars: IntArray, val coeffs: Array<BigInt>)

internal class RealTerms(val vars: IntArray, val coeffs: RealConsts) {
    fun remap(images: IntArray): RealTerms =
        coalesceRealTerms(coeffs.sourceVariables(images), coeffs.sourceCoefficients())

    fun emitKey(sink: KeySink) {
        sink.int(vars.size)
        for (index in vars.indices) {
            sink.int(vars[index])
            val start = coeffs.sourceStart(index)
            val end = coeffs.sourceStart(index + 1)
            sink.int(end - start)
            for (position in start until end) sink.long(coeffs.sourceAt(position).toRawBits())
        }
    }
}

internal fun coalesceLinearTerms(vars: IntArray, coeffs: LongArray): CoalescedTerms =
    requireNotNull(coalesceLongTerms(vars, coeffs)) { "linear coefficient sum overflows Long" }

// Keep zero sums so callers can retain membership and represent a constant comparison.
internal fun coalesceLongTerms(vars: IntArray, coeffs: LongArray): CoalescedTerms? {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    val order = columnOrder(vars) ?: return CoalescedTerms(vars, coeffs)
    val columns = IntArray(vars.size)
    val sums = LongArray(vars.size)
    val size = mergeColumns(
        vars, order, columns,
        place = { to, from -> sums[to] = coeffs[from] },
        add = { to, from -> sums[to] = addExactOrNull(sums[to], coeffs[from]) ?: return null },
    )
    return if (size == vars.size) CoalescedTerms(columns, sums)
    else CoalescedTerms(columns.copyOf(size), sums.copyOf(size))
}

internal fun coalesceWideTerms(vars: IntArray, coeffs: Array<BigInt>): WideTerms {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    val order = columnOrder(vars) ?: return WideTerms(vars.copyOf(), coeffs.copyOf())
    val columns = IntArray(vars.size)
    val sums = coeffs.copyOf()
    val size = mergeColumns(
        vars, order, columns,
        place = { to, from -> sums[to] = coeffs[from] },
        add = { to, from -> sums[to] += coeffs[from] },
    )
    return if (size == vars.size) WideTerms(columns, sums)
    else WideTerms(columns.copyOf(size), sums.copyOfRange(0, size))
}

// Exact and source-tolerance readers can recover the authored contributions even when a rounded sum
// loses their residual or changes their absolute activity.
internal fun coalesceRealTerms(vars: IntArray, coeffs: DoubleArray): RealTerms {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    val order = columnOrder(vars) ?: return RealTerms(vars.copyOf(), RealConsts(coeffs.copyOf()))
    val columns = IntArray(vars.size)
    val sourceCoeffs = DoubleArray(coeffs.size)
    val totals = DoubleArray(vars.size)
    val starts = IntArray(vars.size + 1)
    var position = 0
    val size = mergeColumns(
        vars, order, columns,
        place = { to, from ->
            starts[to] = position
            sourceCoeffs[position++] = coeffs[from]
            totals[to] = coeffs[from]
        },
        add = { to, from ->
            sourceCoeffs[position++] = coeffs[from]
            totals[to] += coeffs[from]
        },
    )
    if (size == vars.size) return RealTerms(columns, RealConsts(sourceCoeffs))
    starts[size] = vars.size
    return RealTerms(columns.copyOf(size), RealConsts(totals.copyOf(size), sourceCoeffs, starts.copyOf(size + 1)))
}

internal fun IntArray.areStrictlyIncreasing(): Boolean {
    for (index in 1 until size) if (this[index - 1] >= this[index]) return false
    return true
}
