package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal val LinearSourceExtension.Piecewise.segmentSelectors: Int get() = if (segments.size == 1) 0 else segments.size

internal fun LinearSourceExtension.Piecewise.lowerPiecewise(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    val choices = IntArray(segmentSelectors)
    val x = columns[input]
    val y = columns[result]
    val expected = if (tolerance.valueBandSelectors == 0) y else Term.ofRealVar(nextReal())
    val slack = if (expected == y) tolerance.absolute else BigFraction.ZERO
    for ((index, segment) in segments.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        val selector = if (choices.isEmpty()) null else nextSelector().also { choices[index] = it }
        fun emit(row: Linear) {
            factors += if (selector == null) row else LinearIndicator(selector, true, row)
        }
        segment.lower?.let {
            val bound = tolerance.shift(it, upper = false)
            emit(Linear.exact(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.GE, bound))
        }
        segment.upper?.let {
            val bound = tolerance.shift(it, upper = true)
            emit(Linear.exact(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.LE, bound))
        }
        if (tolerance.unrestrictedValue) continue
        val terms = intArrayOf(expected, x)
        val coefficients = listOf(BigFraction.ONE, segment.slope.negated())
        if (slack.isZero) {
            emit(Linear.exact(terms, coefficients, LinearOp.EQ, segment.offset))
        } else {
            emit(Linear.exact(terms, coefficients, LinearOp.GE, segment.offset - slack))
            emit(Linear.exact(terms, coefficients, LinearOp.LE, segment.offset + slack))
        }
    }
    if (choices.isNotEmpty()) factors += Linear(IntArray(choices.size) { 1 }, choices, LinearOp.EQ, 1)
    if (expected != y) tolerance.lowerValueBand(y, expected, factors, nextSelector)
    return true
}
