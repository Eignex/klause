package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

internal data class ExplainedLinearBound(
    val value: BigFraction,
    val strict: Boolean,
    val premise: SearchAtomPremise,
)

internal data class PartialLinearImplication(val truth: Boolean, val premise: SearchAtomPremise)

internal data class PartialLinearDeduction(
    val factor: Int,
    val row: Int,
    val variable: Int,
    val truth: Boolean,
    val clause: IntArray,
)

internal data class PartialLinearProbe(
    val visited: Int,
    val eligible: Int,
    val unexplained: Int,
    val stopped: Boolean,
    val deductions: List<PartialLinearDeduction>,
)

internal data class PartialLinearPropagationStats(
    val candidateRows: Int,
    val invocations: Long,
    val visited: Long,
    val eligible: Long,
    val deductions: Long,
    val numericalDeferrals: Long,
    val arithmeticEvaluations: Long,
    val unchangedDeclines: Long,
    val producerNs: Long,
    val sourceAssertionNs: Long,
    val numericalQueryNs: Long,
    val sourceDefinitionAppends: Long,
    val sourceDefinitionNs: Long,
    val sourceBoundCalls: Long,
    val sourceBoundSides: Long,
    val sourceBoundNs: Long,
    val sourceRowVisits: Long,
    val sourceRowTouches: Long,
    val sourceRowInvalidations: Long,
    val operationStops: Long,
)

internal data class PartialLinearSide(val value: BigFraction, val strict: Boolean)

internal data class PartialLinearInputs(val bound: BigFraction, val sides: List<PartialLinearSide?>)

internal fun partialLinearImplication(
    comparison: ExactComparison,
    bound: (column: Int, upper: Boolean) -> ExplainedLinearBound?,
    stop: ExecutionControl,
): PartialLinearImplication? {
    val arithmetic = PartialImplicationArithmetic(stop)
    if (!arithmetic.admit(comparison.bound)) return null
    return partialLinearActivityImplication(comparison,
        { upper -> arithmetic.activity(comparison, upper, bound) }, stop)
}

// Activity providers admit their arithmetic under the same operation allowance as the comparison bound.
internal fun partialLinearActivityImplication(
    comparison: ExactComparison,
    activity: (upper: Boolean) -> ExplainedLinearBound?,
    stop: ExecutionControl,
): PartialLinearImplication? {
    fun implied(
        truth: Boolean, first: ExplainedLinearBound, second: ExplainedLinearBound? = null,
    ): PartialLinearImplication? {
        if (stop()) return null
        val premises = if (second == null) listOf(first.premise) else listOf(first.premise, second.premise)
        return PartialLinearImplication(truth, SearchAtomPremise.All(premises))
    }
    return when (comparison.op) {
        LinearOp.LE -> {
            val upper = activity(true)
            if (upper != null && (upper.value < comparison.bound ||
                    (upper.value == comparison.bound && (!comparison.strict || upper.strict)))
            ) return implied(true, upper)
            val lower = activity(false)
            if (lower != null && (lower.value > comparison.bound ||
                    (lower.value == comparison.bound && (comparison.strict || lower.strict)))
            ) implied(false, lower) else null
        }
        LinearOp.GE -> {
            val lower = activity(false)
            if (lower != null && (lower.value > comparison.bound ||
                    (lower.value == comparison.bound && (!comparison.strict || lower.strict)))
            ) return implied(true, lower)
            val upper = activity(true)
            if (upper != null && (upper.value < comparison.bound ||
                    (upper.value == comparison.bound && (comparison.strict || upper.strict)))
            ) implied(false, upper) else null
        }
        LinearOp.EQ, LinearOp.NE -> {
            val upper = activity(true)
            if (upper != null && (upper.value < comparison.bound || (upper.value == comparison.bound && upper.strict))) {
                return implied(comparison.op == LinearOp.NE, upper)
            }
            val lower = activity(false)
            if (lower != null && (lower.value > comparison.bound || (lower.value == comparison.bound && lower.strict))) {
                return implied(comparison.op == LinearOp.NE, lower)
            }
            if (lower != null && upper != null && lower.value == comparison.bound && upper.value == comparison.bound &&
                !lower.strict && !upper.strict
            ) implied(comparison.op == LinearOp.EQ, lower, upper) else null
        }
    }
}

internal class PartialImplicationArithmetic(private val stop: ExecutionControl) {
    private val stride = PollStride()
    fun admit(value: BigFraction): Boolean {
        val bits = maxOf(value.num.magnitudeBitLength(), value.den.magnitudeBitLength())
        stop.charge(1L + bits / Long.SIZE_BITS)
        return bits <= MAX_BITS && !(stride.due() && stop())
    }

    fun affineValue(value: BigFraction, scale: BigFraction, offset: BigFraction): BigFraction? {
        if (!admit(value) || !admit(scale) || !admit(offset)) return null
        val product = value * scale
        if (!admit(product)) return null
        val result = product + offset
        return result.takeIf(::admit)
    }

    fun activity(
        comparison: ExactComparison,
        upper: Boolean,
        bound: (Int, Boolean) -> ExplainedLinearBound?,
    ): ExplainedLinearBound? {
        var total = BigFraction.ZERO
        var strict = false
        val premises = ArrayList<SearchAtomPremise>()
        for ((column, coefficient) in comparison.terms) {
            stop.charge(1)
            if (!admit(coefficient)) return null
            if (coefficient.isZero) continue
            val side = bound(column, if (coefficient.signum() > 0) upper else !upper) ?: return null
            if (!admit(side.value) || side.premise === SearchAtomPremise.Unavailable) return null
            val product = coefficient * side.value
            if (!admit(product)) return null
            total += product
            if (!admit(total)) return null
            strict = strict || side.strict
            premises += side.premise
        }
        if (stop()) return null
        return ExplainedLinearBound(total, strict, SearchAtomPremise.All(premises))
    }

    private companion object {
        const val MAX_BITS = 4096
    }
}
