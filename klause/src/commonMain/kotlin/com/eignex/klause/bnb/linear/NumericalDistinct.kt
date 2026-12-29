package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.internals.computeBoundsAllDifferent
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

// The LP relaxes the global. A node can be refuted by its integer ranges, and a point that violates
// the chosen polarity needs a split even when every LP column is integral.
internal class NumericalDistinct private constructor(
    private val activator: Int,
    private val operands: List<AllDifferent.Operand>,
    private val fixedTruth: Boolean?,
) {
    private data class Terms(val references: List<Int>, val coefficients: List<BigFraction>)

    private class Range(val lower: BigFraction, val upper: BigFraction, val integral: Boolean)

    fun rejects(
        booleans: Map<Int, Boolean>,
        box: NumericalLinearSearch.BranchBox,
        stop: ExecutionControl,
    ): Boolean? {
        val positive = activator == LinearRow.ALWAYS || booleans.getValue(activator)
        fixedTruth?.let { return it != positive }
        val ranges = ArrayList<Range>()
        val fixed = HashSet<BigFraction>()
        for (operand in operands) {
            if (stop.stoppedAfter(1L + operand.size)) return null
            val range = operand.range(booleans, box) ?: continue
            if (range.lower == range.upper && !fixed.add(range.lower)) return positive
            ranges.add(range)
        }
        if (positive) return overfull(ranges)
        // A false guard requires at least one pair that can meet. Open ranges may still meet anything.
        if (ranges.size != operands.size) return false
        ranges.sortBy { it.lower }
        for (i in 1 until ranges.size) {
            if (stop.stoppedAfter()) return null
            if (ranges[i - 1].upper >= ranges[i].lower) return false
        }
        return true
    }

    private fun AllDifferent.Operand.range(
        booleans: Map<Int, Boolean>,
        box: NumericalLinearSearch.BranchBox,
    ): Range? {
        var lower = constant
        var upper = constant
        var integral = constant.isInteger
        val refs = references
        val weights = coefficients
        for (i in refs.indices) {
            val ref = refs[i]
            val weight = weights[i]
            if (Term.isInt(ref)) {
                val id = Term.intVar(ref)
                val lo = box.lower[id] ?: return null
                val hi = box.upper[id] ?: return null
                val positive = weight.signum() > 0
                lower += weight * (if (positive) lo else hi)
                upper += weight * (if (positive) hi else lo)
                integral = integral && weight.isInteger
            } else if (booleans.getValue(Lit.variable(Term.lit(ref)))) {
                lower += weight
                upper += weight
                integral = integral && weight.isInteger
            }
        }
        return Range(lower, upper, integral)
    }

    // Only the integral subset enters the Hall sweep. Wider and fractional operands still participate
    // in the fixed-value and candidate checks.
    private fun overfull(ranges: List<Range>): Boolean {
        val lower = LongArray(ranges.size)
        val upper = LongArray(ranges.size)
        var size = 0
        for (range in ranges) {
            if (!range.integral) continue
            lower[size] = range.lower.toLongExactOrNull() ?: continue
            upper[size] = range.upper.toLongExactOrNull() ?: continue
            size++
        }
        return !computeBoundsAllDifferent(lower.copyOf(size), upper.copyOf(size), LongArray(size), LongArray(size))
    }

    // On the positive side it suffices to separate one collision. On the negative side any operand
    // could form the required collision.
    fun violation(sample: Sample, stop: ExecutionControl): List<AllDifferent.Operand>? {
        val positive = activator == LinearRow.ALWAYS || sample.boolValue(activator)
        fixedTruth?.let { return if (it == positive) null else emptyList() }
        val seen = HashMap<BigFraction, AllDifferent.Operand>()
        for (operand in operands) {
            if (stop.stoppedAfter(1L + operand.size)) return null
            val value = operand.value(sample::exactIntValue, sample::boolValue) {
                error("discrete distinctness has no real terms")
            }
            val previous = seen.put(value, operand)
            if (previous != null) return if (positive) listOf(previous, operand) else null
        }
        return if (positive) null else operands
    }

    companion object {
        fun capture(factor: AllDifferent, funding: SourceLpFunding, stop: ExecutionControl): NumericalDistinct? {
            val operands = factor.operands
            // The terms are canonical. Parallel expressions coincide everywhere or nowhere, even
            // for unbounded variables. Only their constant offsets decide which.
            val offsets = HashMap<Terms, MutableSet<BigFraction>>()
            for (operand in operands) {
                funding.charge(1L + operand.size)
                if (funding.paused || stop()) return null
                val terms = Terms(operand.references.toList(), operand.coefficients)
                if (!offsets.getOrPut(terms) { HashSet() }.add(operand.constant)) {
                    return NumericalDistinct(factor.activator, operands, fixedTruth = false)
                }
            }
            return NumericalDistinct(factor.activator, operands, true.takeIf { offsets.size <= 1 })
        }
    }
}
