package com.eignex.klause.lp.engine

// One real row over all the columns that `columns` adds, in their order.
internal fun singleRealRowLp(
    coefficients: DoubleArray,
    relation: Relation,
    rhs: Double,
    strict: Boolean = false,
    columns: LpBuilder.() -> Unit,
): LpModel = LpBuilder().apply {
    columns()
    addRealRow(IntArray(coefficients.size) { it }, coefficients, relation, rhs, strict)
}.build(Sense.MINIMIZE)
