package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BigFraction

// `result = max(operands ∪ {constant})`, or the minimum, over real columns in its selector form: the result bounds
// every operand, and exactly one 0/1 selector column per candidate picks the operand the result equals, through an
// indicator row. Every relation is a linear row or a half-reification of one, so the extremum is decided by branching
// on the selectors with linear rows at each node, in whichever arithmetic the LP runs, and no candidate-choice
// disjunction is left for a leaf to settle. [newSelector] allocates one integer column with domain {0, 1}.
internal fun lowerRealExtremum(
    result: Int,
    operands: IntArray,
    constant: BigFraction?,
    max: Boolean,
    factors: MutableList<Factor>,
    newSelector: () -> Int,
) {
    require(result >= 0 && operands.all { it >= 0 })
    require(operands.isNotEmpty() || constant != null) { "an extremum needs an operand" }
    // The result as an operand bounds itself and can always be the one selected, so only the others constrain it.
    val others = operands.distinct().filter { it != result }
    if (others.size < operands.distinct().size) {
        others.forEach { factors += extremumRow(result, it, null, bound(max)) }
        constant?.let { factors += extremumRow(result, null, it, bound(max)) }
        return
    }
    val candidates = others.map { it to null } + listOfNotNull(constant?.let { null to it })
    if (candidates.size == 1) {
        val (operand, value) = candidates.single()
        factors += extremumRow(result, operand, value, LinearOp.EQ)
        return
    }
    val selectors = IntArray(candidates.size)
    for ((index, candidate) in candidates.withIndex()) {
        val (operand, value) = candidate
        factors += extremumRow(result, operand, value, bound(max))
        selectors[index] = newSelector()
        factors += LinearIndicator(selectors[index], whenOne = true,
            extremumRow(result, operand, value, bound(!max)))
    }
    factors += Linear(IntArray(selectors.size) { 1 }, selectors, LinearOp.EQ, 1)
}

// The side on which the result of a maximum lies from each operand, or of a minimum when [max] is false.
private fun bound(max: Boolean): LinearOp = if (max) LinearOp.GE else LinearOp.LE

// `result op operand` for a column operand, or `result op value` for the constant one.
private fun extremumRow(result: Int, operand: Int?, value: BigFraction?, op: LinearOp): ExactLinear =
    if (operand == null) {
        ExactLinear.of(intArrayOf(Term.ofRealVar(result)), listOf(BigFraction.ONE), op, requireNotNull(value))
    } else {
        ExactLinear.of(intArrayOf(Term.ofRealVar(result), Term.ofRealVar(operand)),
            listOf(BigFraction.ONE, BigFraction.ONE.negated()), op, BigFraction.ZERO)
    }
