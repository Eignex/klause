package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.util.numbers.BigFraction

// A dense exact simplex, kept apart from the production engines so it can check them. Bland's rule makes it terminate.
// Every variable is nonnegative and every row reads `a·x <= b`. A strict row reads `a·x <= b - δ` for a small δ > 0,
// and `deltas` holds the δ part of each right-hand side.
internal class ExactReferenceSimplex(private val n: Int, rows: List<ExactRationalInequality>) {
    private val tableau = Array(rows.size) { row ->
        Array(n + rows.size) { if (it == n + row) BigFraction.ONE else BigFraction.ZERO }.also { entries ->
            for ((k, column) in rows[row].columns.withIndex()) entries[column] = rows[row].coefficients[k]
        }
    }
    private val values = Array(rows.size) { rows[it].rhs }
    private val deltas = Array(rows.size) { if (rows[it].strict) BigFraction.MINUS_ONE else BigFraction.ZERO }
    private val basis = IntArray(rows.size) { n + it }

    fun feasible(): Boolean {
        while (true) {
            val row = basis.indices
                .filter { values[it].signum() < 0 || (values[it].isZero && deltas[it].signum() < 0) }
                .minByOrNull { basis[it] } ?: return true
            val enter = tableau[row].indexOfFirst { it.signum() < 0 }
            if (enter < 0) return false
            pivot(row, enter)
        }
    }

    // Valid between `feasible` and `infimum`, which ignores the δ parts.
    fun point(): List<BigFraction> {
        var delta = BigFraction.ONE
        for (row in basis.indices) {
            if (deltas[row].signum() >= 0) continue
            val cap = values[row] * deltas[row].negated().reciprocal()
            if (cap < delta) delta = cap
        }
        delta *= BigFraction.of(1L, 2L)
        val point = MutableList(n) { BigFraction.ZERO }
        for (row in basis.indices) if (basis[row] < n) point[basis[row]] = values[row] + deltas[row] * delta
        return point
    }

    // Null when the objective is unbounded below.
    fun infimum(costs: List<BigFraction>): BigFraction? {
        fun cost(column: Int) = if (column < n) costs[column] else BigFraction.ZERO
        fun overBasis(entry: (Int) -> BigFraction) =
            basis.indices.fold(BigFraction.ZERO) { sum, row -> sum + cost(basis[row]) * entry(row) }
        while (true) {
            val enter = (0 until n + basis.size).firstOrNull { column ->
                cost(column) < overBasis { tableau[it][column] }
            } ?: return overBasis { values[it] }
            var leave = -1
            var step = BigFraction.ZERO
            for (row in basis.indices) {
                if (tableau[row][enter].signum() <= 0) continue
                val ratio = values[row] * tableau[row][enter].reciprocal()
                if (leave < 0 || ratio < step || (ratio == step && basis[row] < basis[leave])) {
                    leave = row
                    step = ratio
                }
            }
            if (leave < 0) return null
            pivot(leave, enter)
        }
    }

    private fun pivot(row: Int, enter: Int) {
        val scale = tableau[row][enter].reciprocal()
        for (column in tableau[row].indices) tableau[row][column] *= scale
        values[row] *= scale
        deltas[row] *= scale
        for (other in basis.indices) {
            val factor = tableau[other][enter]
            if (other == row || factor.isZero) continue
            for (column in tableau[other].indices) tableau[other][column] -= factor * tableau[row][column]
            values[other] -= factor * values[row]
            deltas[other] -= factor * deltas[row]
        }
        basis[row] = enter
    }
}
