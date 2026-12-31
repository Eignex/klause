package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.linear.ExactOrderedTerms
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.util.numbers.BigFraction

internal data class FixedSmtColumn(val value: BigFraction, val premise: SearchAtomPremise)

internal data class SmtTermSubstitution(val column: Int, val coefficient: BigFraction, val fixing: FixedSmtColumn)

internal data class NormalizedSmtTerm(
    val ordered: ExactOrderedTerms,
    val scale: BigFraction,
    val offset: BigFraction,
    val substitutions: List<SmtTermSubstitution>,
) {
    val coefficients: Map<Int, BigFraction> get() = ordered.toMap()

    fun sourceValue(value: BigFraction): BigFraction = scale * value + offset

    fun bound(threshold: BigFraction): BigFraction = (threshold - offset) * scale.reciprocal()

    // The private margin follows all source columns and is never substituted.
    fun withMargin(column: Int, reversed: Boolean): NormalizedSmtTerm {
        val orientedScale = if (reversed && ordered.isNotEmpty()) scale.negated() else scale
        return NormalizedSmtTerm(
            ordered.withAppended(column, orientedScale.reciprocal()),
            orientedScale,
            if (reversed) offset.negated() else offset,
            if (reversed) substitutions.map { it.copy(coefficient = it.coefficient.negated()) } else substitutions,
        )
    }

    fun premise(source: SearchAtomPremise): SearchAtomPremise = if (substitutions.isEmpty()) {
        source
    } else {
        SearchAtomPremise.All(listOf(source) + substitutions.map { it.fixing.premise })
    }
}

internal fun normalizeSmtTerm(
    expression: Map<Int, BigFraction>,
    fixed: Map<Int, FixedSmtColumn> = emptyMap(),
): NormalizedSmtTerm = normalizeSmtTerm(ExactOrderedTerms(expression), fixed)

// Scaling by the first nonzero coefficient lets proportional expressions share a definition.
// The signed scale preserves the direction of the original comparison; substituted fixings retain their premises.
internal fun normalizeSmtTerm(
    ordered: ExactOrderedTerms,
    fixed: Map<Int, FixedSmtColumn> = emptyMap(),
): NormalizedSmtTerm {
    if (ordered.isEmpty()) {
        return NormalizedSmtTerm(ExactOrderedTerms.EMPTY, BigFraction.ONE, BigFraction.ZERO, emptyList())
    }
    var fixedCount = 0
    if (fixed.isNotEmpty()) {
        for (index in 0 until ordered.size) {
            if (ordered.columnAt(index) in fixed) fixedCount++
        }
    }
    if (fixedCount == 0) {
        val scale = ordered.coefficientAt(0)
        val scaled = when (scale) {
            BigFraction.ONE -> ordered
            BigFraction.MINUS_ONE -> ordered.negated()
            else -> {
                val inverse = scale.reciprocal()
                ExactOrderedTerms(
                    ordered.columns,
                    Array(ordered.size) { ordered.coefficientAt(it) * inverse }.asList(),
                )
            }
        }
        return NormalizedSmtTerm(scaled, scale, BigFraction.ZERO, emptyList())
    }
    val residualCount = ordered.size - fixedCount
    val residualColumns = IntArray(residualCount)
    val residualCoefficients = arrayOfNulls<BigFraction>(residualCount)
    val substitutions = ArrayList<SmtTermSubstitution>(fixedCount)
    var offset = BigFraction.ZERO
    var write = 0
    for (index in 0 until ordered.size) {
        val column = ordered.columnAt(index)
        val coefficient = ordered.coefficientAt(index)
        val fixing = fixed[column]
        if (fixing == null) {
            residualColumns[write] = column
            residualCoefficients[write] = coefficient
            write++
        } else {
            offset += coefficient * fixing.value
            substitutions += SmtTermSubstitution(column, coefficient, fixing)
        }
    }
    if (residualCount == 0) {
        return NormalizedSmtTerm(ExactOrderedTerms.EMPTY, BigFraction.ONE, offset, substitutions)
    }
    val scale = checkNotNull(residualCoefficients[0])
    val scaledCoefficients = if (scale == BigFraction.ONE) {
        Array(residualCount) { checkNotNull(residualCoefficients[it]) }
    } else {
        val inverse = scale.reciprocal()
        Array(residualCount) { checkNotNull(residualCoefficients[it]) * inverse }
    }
    return NormalizedSmtTerm(
        ExactOrderedTerms(residualColumns, scaledCoefficients.asList()),
        scale,
        offset,
        substitutions,
    )
}
