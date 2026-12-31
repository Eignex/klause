package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality

// One row per inequality, with a nonnegative slack that is positive when the inequality is strict.
@InternalKlauseApi
fun inequalityLpModel(
    rows: List<ExactRationalInequality>,
    columns: List<ExactLpColumn>,
    objective: ExactLpObjective,
    token: ExecutionControl,
): ExactLpModel? {
    val matrix = List(columns.size) { ArrayList<ExactLpEntry>() }
    for ((index, row) in rows.withIndex()) {
        if (token()) return null
        token.charge(row.columns.size.toLong() + 1L)
        for (entry in row.columns.indices) {
            val column = row.columns[entry]
            if (column !in matrix.indices) return null
            matrix[column] += ExactLpEntry(index, ExactLpNumber.of(row.coefficients[entry]))
        }
    }
    val zero = ExactLpNumber.of(0L)
    return ExactLpModel(
        matrix,
        rows.map { ExactLpNumber.of(it.rhs) },
        columns + rows.map { ExactLpColumn(ExactLpBounds(ExactLpSide(zero, it.strict)), integral = false) },
        rows.map { ExactLpRow(strict = it.strict) },
        objective,
    )
}
