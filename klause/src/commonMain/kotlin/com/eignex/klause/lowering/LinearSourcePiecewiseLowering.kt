package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal val LinearSourceExtension.Piecewise.segmentSelectors: Int get() = if (segments.size == 1) 0 else segments.size

internal fun LinearSourceExtension.Piecewise.lowerPiecewise(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    val choiceLits = IntArray(segmentSelectors)
    val x = columns[input]
    val y = columns[result]
    val expected = if (tolerance.valueBandSelectors == 0) y else Term.ofRealVar(nextReal())
    val slack = if (expected == y) tolerance.absolute else BigFraction.ZERO
    for ((index, segment) in segments.withIndex()) {
        if (stop.stoppedAfter()) return false
        val lit = if (choiceLits.isEmpty()) Lit.NONE else Lit.make(nextBoolean(), true).also { choiceLits[index] = it }
        val reification = if (lit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED
        fun emit(terms: IntArray, coefficients: List<BigFraction>, op: LinearOp, bound: BigFraction) {
            factors += Linear.exact(terms, coefficients, op, bound, reification = reification, activatorLit = lit)
        }
        segment.lower?.let {
            val bound = tolerance.shift(it, upper = false)
            emit(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.GE, bound)
        }
        segment.upper?.let {
            val bound = tolerance.shift(it, upper = true)
            emit(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.LE, bound)
        }
        if (tolerance.unrestrictedValue) continue
        val terms = intArrayOf(expected, x)
        val coefficients = listOf(BigFraction.ONE, segment.slope.negated())
        if (slack.isZero) {
            emit(terms, coefficients, LinearOp.EQ, segment.offset)
        } else {
            emit(terms, coefficients, LinearOp.GE, segment.offset - slack)
            emit(terms, coefficients, LinearOp.LE, segment.offset + slack)
        }
    }
    if (choiceLits.isNotEmpty()) factors += Cardinality(choiceLits, 1, 1)
    if (expected != y) tolerance.lowerValueBand(y, expected, factors, nextBoolean)
    return true
}
