package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.factor.arithmetic.ReifiedSumPropagator
import com.eignex.klause.propagation.factor.bool.ExactPseudoBooleanPropagator
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

internal fun ExactPseudoBooleanPropagator.loadArithmeticReason(
    target: PbAccumulator,
    forced: Int,
    state: PropagationState,
    budget: ArithmeticLearningBudget,
): Boolean {
    budget.spend(bytes = literals.size.toLong() * 12 + 80)
    val weights = Array(literals.size) {
        budget.spend()
        constants.exactCoeff(it)
    }
    return PbArithmeticSource(weights, literals, SumBounds.of(op, constants.exactBound), auxBoolVar)
        .load(target, forced, state, budget)
}

internal fun ReifiedSumPropagator.loadArithmeticReason(
    target: PbAccumulator,
    forced: Int,
    state: PropagationState,
    budget: ArithmeticLearningBudget,
): Boolean {
    budget.spend(bytes = literals.size.toLong() * 48 + 80)
    val exact = Array(coefficients.size) {
        budget.spend()
        bigIntOf(coefficients.at(it))
    }
    return PbArithmeticSource(exact, literals, bounds, auxBoolVar).load(target, forced, state, budget)
}

private val ReifiedSumPropagator.bounds: SumBounds
    get() = SumBounds(
        lower = if (lower == PB_NO_LOWER) null else bigIntOf(lower),
        upper = if (upper == PB_NO_UPPER) null else bigIntOf(upper),
    )

// The range `lower ≤ sum ≤ upper`, with null for an open side.
internal class SumBounds(val lower: BigInt?, val upper: BigInt?) {

    // The sums outside the range, or null when both sides are closed: that is a disjunction, which no single row
    // states.
    fun complement(budget: ArithmeticLearningBudget): SumBounds? {
        if (lower != null && upper != null) return null
        (lower ?: upper)?.let { budget.scalar(it, BIG_ONE) }
        return SumBounds(lower = upper?.let { it + BIG_ONE }, upper = lower?.let { it - BIG_ONE })
    }

    companion object {
        fun of(op: PbOp, bound: BigInt): SumBounds = SumBounds(
            lower = if (op == PbOp.LE) null else bound,
            upper = if (op == PbOp.GE) null else bound,
        )

        fun ofCount(min: Int, max: Int, count: Int): SumBounds = SumBounds(
            lower = if (min == 0) null else bigIntOf(min.toLong()),
            upper = if (max == count) null else bigIntOf(max.toLong()),
        )
    }
}

private class PbArithmeticSource(
    val weights: Array<BigInt>,
    val literals: IntArray,
    val bounds: SumBounds,
    val indicator: Int,
) {
    fun load(target: PbAccumulator, forced: Int, state: PropagationState, budget: ArithmeticLearningBudget): Boolean {
        var active = bounds
        var guard = Lit.NONE
        if (indicator >= 0) {
            if (indicator >= state.problem.numBoolVars) return false
            val truth = state.boolValues[indicator] ?: return false
            // For an indicator deduction, use the opposite implication's contrapositive.
            val wanted = if (forced != Lit.NONE && Lit.variable(forced) == indicator) !truth else truth
            if (!wanted) active = bounds.complement(budget) ?: return false
            guard = Lit.make(indicator, wanted)
        }
        val upper = active.upper
        target.loadPb(weights, literals, active.lower ?: upper ?: return false)
        if (upper != null && (active.lower == null || !lowerSideActs(target, forced, state))) {
            var total = BIG_ZERO
            for (weight in weights) {
                budget.scalar(total, weight)
                total += weight
            }
            budget.spend(work = literals.size.toLong(), bytes = literals.size.toLong() * Int.SIZE_BYTES)
            budget.scalar(total, upper)
            target.loadPb(weights, IntArray(literals.size) { literals[it] xor 1 }, total - upper)
        }
        target.guardedBy(guard)
        return true
    }

    private fun lowerSideActs(target: PbAccumulator, forced: Int, state: PropagationState): Boolean {
        if (forced != Lit.NONE && Lit.variable(forced) != indicator) {
            return (target.coefOf(Lit.variable(forced)) > BIG_ZERO) == Lit.isPositive(forced)
        }
        return target.conflicting(state)
    }
}
