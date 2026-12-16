package com.eignex.klause.theory.qflra

import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.util.sortedNonzeroRowColumns
import com.eignex.util.numbers.BigFraction

internal data class FixedSmtColumn(val value: BigFraction, val premise: SearchAtomPremise)

internal data class SmtTermSubstitution(val column: Int, val coefficient: BigFraction, val fixing: FixedSmtColumn)

internal data class NormalizedSmtTerm(
    val coefficients: Map<Int, BigFraction>,
    val scale: BigFraction,
    val offset: BigFraction,
    val substitutions: List<SmtTermSubstitution>,
) {
    fun sourceValue(value: BigFraction): BigFraction = scale * value + offset

    fun bound(threshold: BigFraction): BigFraction = (threshold - offset) * scale.reciprocal()

    // The private margin follows all source columns and is never substituted.
    fun withMargin(column: Int, reversed: Boolean): NormalizedSmtTerm {
        val orientedScale = if (reversed && coefficients.isNotEmpty()) scale.negated() else scale
        return NormalizedSmtTerm(
            coefficients + (column to orientedScale.reciprocal()),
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
): NormalizedSmtTerm {
    val residual = LinkedHashMap<Int, BigFraction>()
    val substitutions = ArrayList<SmtTermSubstitution>()
    var offset = BigFraction.ZERO
    for (column in sortedNonzeroRowColumns(expression, BigFraction::isZero)) {
        val coefficient = expression.getValue(column)
        val fixing = fixed[column]
        if (fixing == null) {
            residual[column] = coefficient
        } else {
            offset += coefficient * fixing.value
            substitutions += SmtTermSubstitution(column, coefficient, fixing)
        }
    }
    val scale = residual.values.firstOrNull() ?: BigFraction.ONE
    return NormalizedSmtTerm(
        if (scale == BigFraction.ONE) residual else {
            val inverse = scale.reciprocal()
            residual.mapValues { (_, coefficient) -> coefficient * inverse }
        },
        scale,
        offset,
        substitutions,
    )
}
