package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class RootGuardChoice(
    val assumption: Int,
    val comparison: ExactComparison,
    val reaches: Int,
    val gap: Double,
    val booleans: IntArray,
)

internal fun preparedRootGuardOrder(
    factors: Array<Factor>,
    rows: List<PreparedSourceRow>,
    booleans: IntArray,
    point: List<BigFraction>,
    stop: ExecutionControl,
): List<RootGuardChoice> {
    stop.charge(booleans.size * 2L + point.size)
    if (stop()) return emptyList()
    val reach = IntArray(booleans.size * 2)
    for (factor in factors) {
        stop.charge(1L)
        if (stop()) return emptyList()
        val clause = factor as? Clause ?: continue
        if (clause.tautological) continue
        var first = Lit.NONE
        var second = Lit.NONE
        var open = true
        for (literal in clause.literals) {
            stop.charge(1L)
            if (stop()) return emptyList()
            val value = booleans.getOrNull(Lit.variable(literal))
            if (value == null) {
                open = false
                break
            }
            if (value >= 0) {
                if (!Lit.evaluate(literal, value == LIRA_TRUE)) continue
                open = false
                break
            }
            when {
                first == Lit.NONE -> first = literal
                second == Lit.NONE -> second = literal
                else -> {
                    open = false
                    break
                }
            }
        }
        if (open && second != Lit.NONE) {
            reach[first]++
            reach[second]++
        }
    }
    val approximate = DoubleArray(point.size) { point[it].toDouble() }
    val proposals = ArrayList<RootGuardChoice>()
    for (row in rows) {
        stop.charge(row.row.size.toLong() + 1L)
        if (stop()) return emptyList()
        val variable = row.row.activator
        if (variable < 0 || booleans[variable] >= 0 || row.booleans.any { it != variable && booleans[it] < 0 }) continue
        for (positive in listOf(true, false)) {
            val literal = Lit.make(variable, positive)
            if (reach[literal] == 0) continue
            val comparison = row.form.comparison(positive) { booleans[it] == LIRA_TRUE }
            if (comparison.op == LinearOp.NE) continue
            val gap = violationAt(comparison, approximate)
            if (gap.isFinite() && (gap > 0.0 || (gap == 0.0 && comparison.strict))) {
                proposals += RootGuardChoice(literal, comparison, reach[literal], gap, row.booleans)
            }
        }
    }
    val n = proposals.size
    stop.charge(n.toLong() * (1L + Int.SIZE_BITS - n.countLeadingZeroBits()))
    if (stop()) return emptyList()
    return proposals.sortedWith(compareByDescending<RootGuardChoice> { it.reaches }.thenByDescending { it.gap })
}

private fun violationAt(comparison: ExactComparison, point: DoubleArray): Double {
    var activity = 0.0
    for ((column, coefficient) in comparison.terms) activity += point[column] * coefficient.toDouble()
    val residual = activity - comparison.bound.toDouble()
    return when (comparison.op) {
        LinearOp.LE -> residual
        LinearOp.GE -> -residual
        LinearOp.EQ -> kotlin.math.abs(residual)
        LinearOp.NE -> 0.0
    }
}
