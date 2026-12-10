package com.eignex.klause.factor

import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.RealConsts
import com.eignex.util.arrays.argsortByIntKey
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

internal fun coalesceLinearTerms(vars: IntArray, coeffs: IntArray): CoalescedTerms =
    coalesceLinearTerms(vars, LongArray(coeffs.size) { coeffs[it].toLong() })

internal fun coalesceLinearTerms(vars: IntArray, coeffs: LongArray): CoalescedTerms =
    requireNotNull(coalesceLongTerms(vars, coeffs)) { "linear coefficient sum overflows Long" }

// Keep zero sums so callers can retain membership and represent a constant comparison.
internal fun coalesceLongTerms(vars: IntArray, coeffs: LongArray): CoalescedTerms? {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    if (vars.areStrictlyIncreasing()) return CoalescedTerms(vars, coeffs)

    val order = argsortByIntKey(vars.size) { vars[it] }
    val columns = IntArray(vars.size)
    val sums = LongArray(vars.size)
    var size = 0
    for (index in order) {
        val variable = vars[index]
        if (size == 0 || columns[size - 1] != variable) {
            columns[size] = variable
            sums[size++] = coeffs[index]
        } else {
            sums[size - 1] = addExactOrNull(sums[size - 1], coeffs[index]) ?: return null
        }
    }
    return if (size == vars.size) CoalescedTerms(columns, sums)
    else CoalescedTerms(columns.copyOf(size), sums.copyOf(size))
}

internal fun coalesceWideTerms(vars: IntArray, coeffs: Array<BigInt>): WideTerms {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    if (vars.areStrictlyIncreasing()) return WideTerms(vars.copyOf(), coeffs.copyOf())

    val order = argsortByIntKey(vars.size) { vars[it] }
    val columns = IntArray(vars.size)
    val sums = coeffs.copyOf()
    var size = 0
    for (index in order) {
        val variable = vars[index]
        if (size == 0 || columns[size - 1] != variable) {
            columns[size] = variable
            sums[size++] = coeffs[index]
        } else {
            sums[size - 1] += coeffs[index]
        }
    }
    return if (size == vars.size) WideTerms(columns, sums)
    else WideTerms(columns.copyOf(size), sums.copyOfRange(0, size))
}

// Exact and source-tolerance readers can recover the authored contributions even when a rounded sum
// loses their residual or changes their absolute activity.
internal fun coalesceRealTerms(vars: IntArray, coeffs: DoubleArray): RealTerms {
    require(vars.size == coeffs.size) { "coeffs/vars length mismatch" }
    if (vars.areStrictlyIncreasing()) return RealTerms(vars.copyOf(), RealConsts(coeffs.copyOf()))
    val order = argsortByIntKey(vars.size) { vars[it] }
    val columns = IntArray(vars.size)
    val sourceCoeffs = DoubleArray(coeffs.size) { coeffs[order[it]] }
    val totals = DoubleArray(vars.size)
    val starts = IntArray(vars.size + 1)
    var size = 0
    for (position in order.indices) {
        val variable = vars[order[position]]
        if (size == 0 || columns[size - 1] != variable) {
            columns[size] = variable
            starts[size] = position
            totals[size++] = sourceCoeffs[position]
        } else {
            totals[size - 1] += sourceCoeffs[position]
        }
    }
    if (size == vars.size) return RealTerms(columns, RealConsts(sourceCoeffs))
    starts[size] = vars.size
    return RealTerms(columns.copyOf(size), RealConsts(totals.copyOf(size), sourceCoeffs, starts.copyOf(size + 1)))
}

internal fun IntArray.areStrictlyIncreasing(): Boolean {
    for (index in 1 until size) if (this[index - 1] >= this[index]) return false
    return true
}
