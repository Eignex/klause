package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.numeric.toInwardLowerDouble
import com.eignex.klause.util.numeric.toInwardUpperDouble
import com.eignex.util.numbers.BigFraction

// Every envelope bound is stated once. One Boolean selector picks an attaining branch with a reverse implied bound.
@InternalKlauseApi
fun lowerRealExtremum(
    result: Int,
    operands: IntArray,
    constant: BigFraction?,
    max: Boolean,
    factors: MutableList<Factor>,
    newSelector: () -> Int,
) = lowerExtremum(Term.ofRealVar(result), operands.map { ExtremumOperand(Term.ofRealVar(it)) }, constant, max,
    factors, newSelector)

internal fun extremumSelectors(result: Int?, operands: List<ExtremumOperand>, constant: BigFraction?): Int {
    val count = operands.toSet().size + if (constant == null) 0 else 1
    return if (count > 1 && (result == null || ExtremumOperand(result) !in operands)) count else 0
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
    val selectorLits = IntArray(candidates.size)
    for ((index, candidate) in candidates.withIndex()) {
        val (operand, value) = candidate
        factors += extremumRow(result, operand, value, bound(max), slack)
        val lit = Lit.make(newSelector(), true)
        selectorLits[index] = lit
        factors += extremumRow(result, operand, value, bound(!max), slack, Linear.Reification.IMPLIED, lit)
    }
    factors += Cardinality(selectorLits, 1, 1)
}

private fun bound(max: Boolean): LinearOp = if (max) LinearOp.GE else LinearOp.LE

private fun extremumRow(
    result: Int,
    operand: ExtremumOperand?,
    value: BigFraction?,
    op: LinearOp,
    slack: BigFraction,
    reification: Linear.Reification = Linear.Reification.NONE,
    activatorLit: Int = Lit.NONE,
): Linear {
    val shift = if (op == LinearOp.GE) slack.negated() else slack
    return if (operand == null) {
        val side = requireNotNull(value) + shift
        val bound = if (!slack.isZero && Term.isReal(result)) side.withinFloatSide(op) else side
        Linear.exact(intArrayOf(result), listOf(BigFraction.ONE), op, bound,
            reification = reification, activatorLit = activatorLit)
    } else {
        Linear.exact(intArrayOf(result, operand.term),
            listOf(BigFraction.ONE, if (operand.negated) BigFraction.ONE else BigFraction.MINUS_ONE),
            op, shift, reification = reification, activatorLit = activatorLit)
    }
}

// A rounded scalar side may include an additional binary64 value just outside the original source band.
private fun BigFraction.withinFloatSide(op: LinearOp): BigFraction {
    val inner = when (op) {
        LinearOp.LE -> toInwardUpperDouble()
        LinearOp.GE -> toInwardLowerDouble()
        else -> toDouble()
    }
    return BigFraction.ofDouble(inner) ?: this
}

internal data class ExtremumOperand(val term: Int, val negated: Boolean = false)
