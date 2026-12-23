package com.eignex.klause.lp

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.simplex.exact.ExactDoubleBoundedRow
import com.eignex.klause.simplex.exact.ExactDoubleBoundedSplit
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A row is bounded from both sides exactly when no direction of the recession cone `Ax <= 0` decreases it.
// Maximizing `sum t(i)` under `a(i) x + t(i) <= 0` and `0 <= t(i) <= 1` settles every row in one LP: `t(i) = 1` marks
// an unbounded row, and the duals combine the others to zero with positive weights, which bounds each from below.
internal fun sourceDoubleBoundedSplit(
    rows: List<ExactRationalInequality>,
    variables: Int,
    budget: SourceLpBudget,
    cancellation: ExecutionControl,
): ExactDoubleBoundedSplit = budget.run(rows, variables, cancellation) { token ->
    val paired = pairedSourceLowerBounds(rows, token)?.lower ?: return@run ExactDoubleBoundedSplit.Unknown
    if (rows.indices.any { row -> paired[row]?.let { it > rows[row].rhs } == true }) {
        return@run ExactDoubleBoundedSplit.Unknown
    }
    val unpaired = rows.indices.filter { paired[it] == null }
    val lower = paired.toMutableList()
    if (unpaired.isNotEmpty()) {
        val weights = recessionWeights(rows, unpaired, variables, budget, token)
            ?: return@run ExactDoubleBoundedSplit.Unknown
        var slack = BigFraction.ZERO
        var strict = false
        for (row in rows.indices) {
            if (weights[row].isZero) continue
            slack += weights[row] * rows[row].rhs
            strict = strict || rows[row].strict
        }
        if (slack < BigFraction.ZERO || (slack.isZero && strict)) return@run ExactDoubleBoundedSplit.Infeasible
        for (row in unpaired) {
            if (!weights[row].isZero) lower[row] = rows[row].rhs - slack * weights[row].reciprocal()
        }
        if (!slack.isZero && !tightenLowerBounds(rows, unpaired, lower, variables, budget, token)) {
            return@run ExactDoubleBoundedSplit.Infeasible
        }
        if (token()) return@run ExactDoubleBoundedSplit.Unknown
    }
    ExactDoubleBoundedSplit.Split(
        rows.indices.mapNotNull { row -> lower[row]?.let { ExactDoubleBoundedRow(row, rows[row], it) } },
        rows.indices.filter { lower[it] == null },
    )
} ?: ExactDoubleBoundedSplit.Unknown

// Nonnegative row weights that sum the rows to the zero combination, positive on every unpaired row the cone cannot
// decrease; null unless the exact point and duals agree on every unpaired row.
private fun recessionWeights(
    rows: List<ExactRationalInequality>,
    unpaired: List<Int>,
    variables: Int,
    budget: SourceLpBudget,
    token: ExecutionControl,
): List<BigFraction>? {
    val slackOf = IntArray(rows.size) { -1 }
    for ((index, row) in unpaired.withIndex()) slackOf[row] = variables + index
    val cone = rows.mapIndexed { index, row ->
        if (token()) return null
        if (slackOf[index] < 0) {
            ExactRationalInequality(row.columns, row.coefficients, BigFraction.ZERO)
        } else {
            ExactRationalInequality(row.columns + slackOf[index], row.coefficients + BigFraction.ONE, BigFraction.ZERO)
        }
    }
    val total = ExactRationalInequality(
        IntArray(unpaired.size) { variables + it },
        List(unpaired.size) { BigFraction.MINUS_ONE },
        BigFraction.ZERO,
    )
    val result = SourceLp(cone + total, variables + unpaired.size, budget) { column ->
        if (column < variables) ExactLpBounds() else UNIT_INTERVAL
    }.use { it.solve(token, activity = rows.size) } ?: return null
    val point = result.exactPrimal ?: return null
    val weights = result.rowMultipliers()?.take(rows.size)?.map { if (it < BigFraction.ZERO) it.negated() else it }
        ?: return null
    val consistent = unpaired.all { row ->
        val slack = point[slackOf[row]]
        if (weights[row].isZero) slack == BigFraction.ONE else slack.isZero
    }
    return weights.takeIf { consistent && combinesToZero(rows, weights, token) }
}

private fun CertifiedLpResult.rowMultipliers(): List<BigFraction>? =
    bound?.dualMultipliers ?: bound?.certificate?.exactMultipliers()

private fun combinesToZero(
    rows: List<ExactRationalInequality>,
    weights: List<BigFraction>,
    token: ExecutionControl,
): Boolean {
    val sum = HashMap<Int, BigFraction>()
    for (index in rows.indices) {
        if (token()) return false
        if (weights[index].isZero) continue
        val row = rows[index]
        for (entry in row.columns.indices) {
            val next = (sum[row.columns[entry]] ?: BigFraction.ZERO) + row.coefficients[entry] * weights[index]
            if (next.isZero) sum.remove(row.columns[entry]) else sum[row.columns[entry]] = next
        }
    }
    return sum.isEmpty()
}

// The certified weights already make every bounded range finite. Tighter ranges only shorten the search over them, so
// this stops at the first bound its share of the budget cannot settle. False means the rows are contradictory.
private fun tightenLowerBounds(
    rows: List<ExactRationalInequality>,
    unpaired: List<Int>,
    lower: MutableList<BigFraction?>,
    variables: Int,
    budget: SourceLpBudget,
    token: ExecutionControl,
): Boolean = budget.withinHalfAllowance {
    SourceLp(rows, variables, budget).use { source ->
        for (row in unpaired) {
            val current = lower[row] ?: continue
            val result = source.solve(token, activity = row) ?: break
            if (result.verdict == LpVerdict.INFEASIBLE) return@use false
            val bound = result.lowerBound ?: break
            if (bound > rows[row].rhs) return@use false
            if (bound > current) lower[row] = bound
        }
        true
    }
}

private val UNIT_INTERVAL = ExactLpBounds(
    ExactLpSide(ExactLpNumber.of(0L)),
    ExactLpSide(ExactLpNumber.of(1L)),
)
