package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.holds
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.BigFraction

internal data class ExplainedLinearBound(
    val value: BigFraction,
    val strict: Boolean,
    val premise: SearchAtomPremise,
)

internal data class PartialLinearImplication(val truth: Boolean, val premise: SearchAtomPremise)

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
    val upper by lazy { activity(true) }
    val lower by lazy { activity(false) }
    fun implied(truth: Boolean, vararg sides: ExplainedLinearBound): PartialLinearImplication? =
        if (stop()) null else PartialLinearImplication(truth, SearchAtomPremise.All(sides.map { it.premise }))

    // The upper activity when it lies below the comparison's bound, or the lower activity when it lies above.
    // An activity that can equal the bound counts only when [closed].
    fun separated(ofUpper: Boolean, closed: Boolean): ExplainedLinearBound? = (if (ofUpper) upper else lower)?.takeIf {
        (if (ofUpper) LinearOp.LE else LinearOp.GE)
            .holds(it.value.compareTo(comparison.bound), strict = !closed && !it.strict)
    }
    if (comparison.op == LinearOp.LE || comparison.op == LinearOp.GE) {
        val ofUpper = comparison.op == LinearOp.LE
        separated(ofUpper, closed = !comparison.strict)?.let { return implied(true, it) }
        return separated(!ofUpper, closed = comparison.strict)?.let { implied(false, it) }
    }
    (separated(ofUpper = true, closed = false) ?: separated(ofUpper = false, closed = false))?.let {
        return implied(comparison.op == LinearOp.NE, it)
    }
    val from = lower?.takeIf { it.value == comparison.bound && !it.strict } ?: return null
    val to = upper?.takeIf { it.value == comparison.bound && !it.strict } ?: return null
    return implied(comparison.op == LinearOp.EQ, from, to)
}

internal class PartialImplicationArithmetic(private val stop: ExecutionControl) {
    private val stride = PollStride()
    fun admit(value: BigFraction): Boolean {
        val bits = value.maxBitLength()
        stop.charge(1L + bits / Long.SIZE_BITS)
        return bits <= MAX_IMPLICATION_BITS && !(stride.due() && stop())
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
        comparison.ordered.forEach { column, coefficient ->
            stop.charge(1)
            if (!admit(coefficient)) return null
            if (coefficient.isZero) return@forEach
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
}
