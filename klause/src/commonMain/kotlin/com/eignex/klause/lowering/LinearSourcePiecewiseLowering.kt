package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceExtension.Piecewise.lowerPiecewise(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    require(tolerance.relative.isZero) { "piecewise-linear constraints require zero relative feasibility tolerance" }
    val choices = IntArray(selectors(tolerance))
    val x = columns[input]
    val y = columns[result]
    val slack = tolerance.absolute
    for ((index, segment) in segments.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        val selector = if (choices.isEmpty()) null else nextSelector().also { choices[index] = it }
        fun emit(row: ExactLinear) {
            factors += if (selector == null) row else LinearIndicator(selector, true, row)
        }
        segment.lower?.let { emit(ExactLinear.of(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.GE, it - slack)) }
        segment.upper?.let { emit(ExactLinear.of(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.LE, it + slack)) }
        val terms = intArrayOf(y, x)
        val coefficients = listOf(BigFraction.ONE, segment.slope.negated())
        if (slack.isZero) {
            emit(ExactLinear.of(terms, coefficients, LinearOp.EQ, segment.offset))
        } else {
            emit(ExactLinear.of(terms, coefficients, LinearOp.GE, segment.offset - slack))
            emit(ExactLinear.of(terms, coefficients, LinearOp.LE, segment.offset + slack))
        }
    }
    if (choices.isNotEmpty()) factors += Linear(IntArray(choices.size) { 1 }, choices, LinearOp.EQ, 1)
    return true
}
