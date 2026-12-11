package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.util.ExecutionControl

internal class RootGuardChoice(
    val assumption: Int,
    val comparison: ExactComparison,
    val booleans: IntArray,
    val address: RowAddress,
)

internal fun preparedRootGuardChoice(
    rows: List<PreparedSourceRow>,
    booleans: IntArray,
    assumption: Int,
    stop: ExecutionControl,
): RootGuardChoice? {
    val variable = Lit.variable(assumption)
    val value = booleans.getOrNull(variable) ?: return null
    if (value >= 0) return null
    for (row in rows) {
        stop.charge(1L)
        if (stop()) return null
        if (row.row.activator != variable) continue
        stop.charge(row.row.size.toLong() + row.booleans.size)
        if (stop() || row.booleans.any { it != variable && booleans[it] < 0 }) return null
        val comparison = row.form.comparison(Lit.isPositive(assumption)) { booleans[it] == LIRA_TRUE }
        if (comparison.op == LinearOp.NE) return null
        return RootGuardChoice(assumption, comparison, row.booleans, row.address)
    }
    return null
}
