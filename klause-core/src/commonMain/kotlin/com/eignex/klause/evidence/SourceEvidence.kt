package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

/** An exact affine inequality `sum(coefficients * coordinates) <= rhs`. */
class SourceInequality(
    coefficients: Map<SourceCoordinate, BigFraction>,
    /** Exact right-hand side. */
    val rhs: BigFraction,
    /** Whether equality is excluded. */
    val strict: Boolean = false,
) {
    private val captured = coefficients.filterValues { !it.isZero }.toMap()

    /** Nonzero coefficients in original source coordinates. */
    val coefficients: Map<SourceCoordinate, BigFraction> get() = captured.toMap()

    @InternalKlauseApi
    fun hasOnlyCoordinates(coordinates: Set<SourceCoordinate>): Boolean =
        captured.keys.all { it in coordinates }

    override fun equals(other: Any?): Boolean = other is SourceInequality &&
        captured == other.captured && rhs == other.rhs && strict == other.strict

    override fun hashCode(): Int = 31 * (31 * captured.hashCode() + rhs.hashCode()) + strict.hashCode()
}

/** Outcome of checking a point against original source semantics. */
sealed interface SourceEvidenceCheck {
    /** Every source check succeeded. */
    data object Checked : SourceEvidenceCheck

    /** The point disagrees with the original source. */
    data class Rejected(
        /** Disagreement with the original source. */
        val reason: String,
    ) : SourceEvidenceCheck

    /** A supported source checker is unavailable. */
    data class Unavailable(
        /** Unsupported checking or exhausted allowance. */
        val reason: String,
    ) : SourceEvidenceCheck
}
