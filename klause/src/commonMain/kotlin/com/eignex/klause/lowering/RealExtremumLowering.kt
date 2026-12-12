package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

internal data class ExtremumOperand(val term: Int, val negated: Boolean = false)

// Every envelope bound is stated once. One selector picks an attaining branch with a reverse indicator bound.
internal fun lowerRealExtremum(
    result: Int,
    operands: IntArray,
    constant: BigFraction?,
    max: Boolean,
    factors: MutableList<Factor>,
    newSelector: () -> Int,
) = lowerExtremum(Term.ofRealVar(result), operands.map { ExtremumOperand(Term.ofRealVar(it)) }, constant, max,
    factors, newSelector)

internal fun extremumSelectors(result: Int, operands: List<ExtremumOperand>, constant: BigFraction?): Int {
    val count = operands.toSet().size + if (constant == null) 0 else 1
    return if (count > 1 && ExtremumOperand(result) !in operands) count else 0
}

internal fun lowerExtremum(
    result: Int,
    operands: List<ExtremumOperand>,
    constant: BigFraction?,
    max: Boolean,
    factors: MutableList<Factor>,
    newSelector: () -> Int,
    slack: BigFraction = BigFraction.ZERO,
) {
    require(operands.isNotEmpty() || constant != null) { "an extremum needs an operand" }
    val distinct = operands.distinct()
    val resultOperand = ExtremumOperand(result)
    if (resultOperand in distinct) {
        // The result itself can always attain the extremum.
        distinct.filterNot { it == resultOperand }.forEach {
            factors += extremumRow(result, it, null, bound(max), slack)
        }
        constant?.let { factors += extremumRow(result, null, it, bound(max), slack) }
        return
    }
    val candidates = distinct.map { it to null } + listOfNotNull(constant?.let { null to it })
    if (candidates.size == 1) {
        val (operand, value) = candidates.single()
        if (slack.isZero) {
            factors += extremumRow(result, operand, value, LinearOp.EQ, slack)
        } else {
            factors += extremumRow(result, operand, value, LinearOp.LE, slack)
            factors += extremumRow(result, operand, value, LinearOp.GE, slack)
        }
        return
    }
    val selectors = IntArray(candidates.size)
    for ((index, candidate) in candidates.withIndex()) {
        val (operand, value) = candidate
        factors += extremumRow(result, operand, value, bound(max), slack)
        selectors[index] = newSelector()
        factors += LinearIndicator(selectors[index], whenOne = true,
            extremumRow(result, operand, value, bound(!max), slack))
    }
    factors += Linear(IntArray(selectors.size) { 1 }, selectors, LinearOp.EQ, 1)
}

private fun bound(max: Boolean): LinearOp = if (max) LinearOp.GE else LinearOp.LE

private fun extremumRow(
    result: Int,
    operand: ExtremumOperand?,
    value: BigFraction?,
    op: LinearOp,
    slack: BigFraction,
): ExactLinear {
    val shift = if (op == LinearOp.GE) slack.negated() else slack
    return if (operand == null) {
        val side = requireNotNull(value) + shift
        val bound = if (!slack.isZero && Term.isReal(result)) side.withinFloatSide(op) else side
        ExactLinear.of(intArrayOf(result), listOf(BigFraction.ONE), op, bound)
    } else {
        ExactLinear.of(intArrayOf(result, operand.term),
            listOf(BigFraction.ONE, if (operand.negated) BigFraction.ONE else BigFraction.MINUS_ONE),
            op, shift)
    }
}

// A rounded scalar side may include an additional binary64 value just outside the original source band.
private fun BigFraction.withinFloatSide(op: LinearOp): BigFraction {
    val value = toDouble()
    val rounded = BigFraction.ofDouble(value) ?: return this
    val inner = when {
        op == LinearOp.LE && rounded > this -> value.nextDown()
        op == LinearOp.GE && rounded < this -> value.nextUp()
        else -> value
    }
    return BigFraction.ofDouble(inner) ?: this
}
