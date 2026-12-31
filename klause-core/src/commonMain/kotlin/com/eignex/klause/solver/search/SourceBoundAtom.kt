package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.linear.integerLowerBound
import com.eignex.klause.ir.linear.integerUpperBound
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** One exact coefficient over an existing source integer or real variable id. */
data class SourceBoundTerm(
    /** A [SearchIntValue] or [SearchRealValue]; other source kinds decline registration. */
    val source: SearchValueKey,
    /** Exact coefficient in source coordinates. */
    val coefficient: BigFraction,
)

/** Optional normalization caps for source expressions and exact thresholds; null defers to caller execution control. */
data class SourceBoundLimits(
    /** Maximum input terms, including duplicates and zeros; null disables the fixed cap. */
    val maxTerms: Int? = null,
    /** Maximum numerator or denominator bits in inputs and normalized results; null disables the fixed cap. */
    val maxBits: Int? = null,
) {
    init {
        require(maxTerms == null || maxTerms >= 0)
        require(maxBits == null || maxBits > 0)
    }
}

/** An exact source predicate understood independently of its compatibility representation. */
interface SourceBoundPredicate : SearchTheoryDecision {
    /** Canonical immutable source meaning used for registration and arithmetic checks. */
    val sourceBound: SourceBoundAtom
}

/**
 * An immutable source-linear bound, independent of LP columns, transformations and finite CP domains.
 *
 * Terms are combined and sorted by source kind/id; constants are moved into [threshold]. Structural
 * equality is canonical within that convention, without identifying positive scalar multiples.
 * The caller verifies that typed source ids belong to the session's immutable source model.
 */
class SourceBoundAtom private constructor(
    private val sourceTerms: List<SourceBoundTerm>,
    /** Exact bound on the source-linear activity. */
    val threshold: BigFraction,
    /** True for an upper bound; false for a lower bound. */
    val upper: Boolean,
    /** Whether equality at the threshold is excluded. */
    val strict: Boolean,
) : SourceBoundPredicate {
    override val sourceBound: SourceBoundAtom get() = this

    /** Source coefficients, returned as a copy to preserve registered meaning. */
    val terms: List<SourceBoundTerm> get() = sourceTerms.toList()

    override fun equals(other: Any?): Boolean {
        val bound = (other as? SourceBoundPredicate)?.sourceBound ?: return false
        return sourceTerms == bound.sourceTerms && threshold == bound.threshold && upper == bound.upper &&
            strict == bound.strict
    }

    override fun hashCode(): Int = ((sourceTerms.hashCode() * 31 + threshold.hashCode()) * 31 + upper.hashCode()) *
        31 + strict.hashCode()

    /** Exact source branch constructors; unsupported inputs and resource limits decline atomically. */
    companion object {
        @InternalKlauseApi
        fun side(
            terms: List<SourceBoundTerm>,
            threshold: BigFraction,
            upper: Boolean,
            stop: ExecutionControl = ExecutionControl.Never,
        ): SourceBoundAtom? {
            val limits = SourceBoundLimits()
            if (!threshold.fits(limits) || stop.stoppedAfter(threshold.wordCost())) return null
            return SourceBoundAtom(normalize(terms, limits, stop) ?: return null, threshold, upper, strict = false)
        }

        /**
         * Register `activity + constant <= floor(value)` and `activity + constant >= floor(value) + 1`.
         *
         * Every retained coefficient and the constant must be integral, and every retained variable
         * must be a source integer. This syntactic lattice proof makes the alternatives exhaustive;
         * arbitrary transformed rational terms can instead use [rationalSplit]. No narrowing occurs.
         */
        fun integerSplit(
            context: SearchContext,
            terms: List<SourceBoundTerm>,
            value: BigFraction,
            constant: BigFraction = BigFraction.ZERO,
            limits: SourceBoundLimits = SourceBoundLimits(),
        ): SearchTheoryAtom? {
            val stop = context.executionControls.cancellation
            if (!value.fits(limits) || !constant.fits(limits) || !constant.isInteger) return null
            if (stop.stoppedAfter(value.wordCost() + constant.wordCost())) return null
            val normalized = normalize(terms, limits, stop) ?: return null
            if (normalized.any { it.source !is SearchIntValue || !it.coefficient.isInteger }) return null
            val upper = value.floor() - constant
            val lower = upper + BigFraction.ONE
            if (!upper.fits(limits) || !lower.fits(limits) || stop.stoppedAfter(upper.wordCost())) return null
            return context.registerAtom(
                SourceBoundAtom(normalized, upper, upper = true, strict = false),
                SourceBoundAtom(normalized, lower, upper = false, strict = false),
            )
        }

        // Register the bound of [threshold] on one side of the activity with its complement. The upper side is the
        // positive decision. An integral activity takes the sides of [integerSplit], so that a bound shares its name
        // with integer branching; the registry refuses one decision under two complements.
        @InternalKlauseApi
        fun boundSplit(
            context: SearchContext,
            terms: List<SourceBoundTerm>,
            threshold: BigFraction,
            upper: Boolean,
            strict: Boolean,
        ): SearchTheoryAtom? {
            if (terms.any { it.source !is SearchIntValue || !it.coefficient.isInteger }) {
                return rationalSplit(context, terms, threshold, strict = if (upper) strict else !strict)
            }
            val last = if (upper) threshold.integerUpperBound(strict)
            else threshold.integerLowerBound(strict) - BigFraction.ONE
            return integerSplit(context, terms, last)
        }

        /** Register an exact rational upper bound and its lower complement with opposite strictness. */
        fun rationalSplit(
            context: SearchContext,
            terms: List<SourceBoundTerm>,
            threshold: BigFraction,
            strict: Boolean = false,
            constant: BigFraction = BigFraction.ZERO,
            limits: SourceBoundLimits = SourceBoundLimits(),
        ): SearchTheoryAtom? {
            val stop = context.executionControls.cancellation
            if (!threshold.fits(limits) || !constant.fits(limits)) return null
            if (stop.stoppedAfter(threshold.wordCost() + constant.wordCost())) return null
            val normalized = normalize(terms, limits, stop) ?: return null
            val shifted = threshold - constant
            if (!shifted.fits(limits) || stop.stoppedAfter(shifted.wordCost())) return null
            return context.registerAtom(
                SourceBoundAtom(normalized, shifted, upper = true, strict = strict),
                SourceBoundAtom(normalized, shifted, upper = false, strict = !strict),
            )
        }

        private fun normalize(
            terms: List<SourceBoundTerm>,
            limits: SourceBoundLimits,
            stop: ExecutionControl,
        ): List<SourceBoundTerm>? {
            if (limits.maxTerms != null && terms.size > limits.maxTerms) return null
            val coefficients = HashMap<SearchValueKey, BigFraction>()
            for (term in terms) {
                val variable = when (val source = term.source) {
                    is SearchIntValue -> source.variable
                    is SearchRealValue -> source.variable
                    else -> return null
                }
                if (variable < 0 || !term.coefficient.fits(limits)) return null
                val existing = coefficients[term.source]
                val cost = term.coefficient.wordCost() + (existing?.wordCost() ?: 0L)
                if (stop.stoppedAfter(cost)) return null
                val sum = if (existing == null) term.coefficient else existing + term.coefficient
                if (!sum.fits(limits)) return null
                if (sum.isZero) coefficients.remove(term.source) else coefficients[term.source] = sum
            }
            if (coefficients.size > 1 && stop.stoppedAfter(coefficients.size.toLong())) return null
            return coefficients.map { SourceBoundTerm(it.key, it.value) }.sortedWith(
                compareBy<SourceBoundTerm> { it.source is SearchRealValue }.thenBy {
                    when (val source = it.source) {
                        is SearchIntValue -> source.variable
                        is SearchRealValue -> source.variable
                        else -> error("only scalar source variables are normalized")
                    }
                },
            )
        }

        private fun BigFraction.fits(limits: SourceBoundLimits): Boolean =
            limits.maxBits == null || maxBitLength() <= limits.maxBits

        private fun BigFraction.wordCost(): Long =
            1L + (numeratorBitLength().toLong() + denominatorBitLength()) / Long.SIZE_BITS
    }
}
