package com.eignex.klause.theory.qflra

import com.eignex.klause.solver.search.SearchAtomPremise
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
    val ordered = expression.entries.sortedBy { it.key }
    return normalizeOrderedSmtTerm(ordered.size, fixed, { ordered[it].key }, { ordered[it].value })
}

internal fun normalizeSmtTerm(
    columns: IntArray,
    coefficients: List<BigFraction>,
    fixed: Map<Int, FixedSmtColumn>,
): NormalizedSmtTerm = normalizeOrderedSmtTerm(columns.size, fixed, { columns[it] }, { coefficients[it] })

private inline fun normalizeOrderedSmtTerm(
    size: Int,
    fixed: Map<Int, FixedSmtColumn>,
    columnAt: (Int) -> Int,
    coefficientAt: (Int) -> BigFraction,
): NormalizedSmtTerm {
    val residual = LinkedHashMap<Int, BigFraction>()
    val substitutions = ArrayList<SmtTermSubstitution>()
    var offset = BigFraction.ZERO
    for (index in 0 until size) {
        val coefficient = coefficientAt(index)
        if (coefficient.isZero) continue
        val column = columnAt(index)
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
