package com.eignex.klause.ir

internal fun sourceVariable(
    name: String,
    integer: Boolean,
    lower: Long? = null,
    upper: Long? = null,
): LinearSourceVariable =
    LinearSourceVariable(name, integer, lower?.let(SemanticRational::ofLong), upper?.let(SemanticRational::ofLong))

internal fun sourceTerms(vararg terms: Pair<Int, Long>): List<LinearSourceTerm> =
    terms.map { (column, value) -> LinearSourceTerm(column, SemanticRational.ofLong(value)) }

internal fun sourceRow(vararg terms: Pair<Int, Long>, lower: Long? = null, upper: Long? = null): LinearSourceRow =
    LinearSourceRow(
        sourceTerms(*terms), lower?.let(SemanticRational::ofLong), upper?.let(SemanticRational::ofLong),
    )
