package com.eignex.klause.lp.bnb

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.ExactColumnValues
import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactRowForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.exactForm
import com.eignex.klause.solution.Sample
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// Binary64 rows over discrete columns alone have no propagator, and a rounded or propagated point can lie off the LP
// point that satisfied them. An integral point is checked against them before it counts.
internal class BnbDiscreteRows(
    private val problem: Problem,
    private val rowTolerance: Double = bnbRowTolerance(),
) {
    private val rows = problem.factors.filterIsInstance<Linear>()
        .filter { it.hasRealStorage && it.realVars.isEmpty() }
        .flatMap { factor ->
            val guard = if (factor.isImplied) factor.activatorLit else Lit.NONE
            (factor.guardedForm ?: factor.linearForm)?.rows.orEmpty().map { row ->
                Row(guard, row.activator, row.exactForm(problem.numRealVars))
            }
        }

    private class Row(val guard: Int, val activator: Int, val form: ExactRowForm)

    fun hold(sample: Sample, numerical: Boolean): Boolean {
        if (rows.isEmpty()) return true
        val values = object : ExactColumnValues {
            override fun at(column: Int): BigFraction = BigFraction.ofLong(sample.ints[column - problem.numRealVars])
        }
        return rows.all { row ->
            if (row.guard != Lit.NONE && !Lit.evaluate(row.guard, sample.bools[Lit.variable(row.guard)])) {
                return@all true
            }
            val truth = row.activator == LinearRow.ALWAYS || sample.bools[row.activator]
            val comparison = row.form.comparison(truth) { sample.bools[it] }
            comparison.holdsAt(values) || (numerical && comparison.holdsNearly(values))
        }
    }

    // The node LP satisfies a closed row within its tolerance. An open side excludes its endpoint outright.
    private fun ExactComparison.holdsNearly(values: ExactColumnValues): Boolean {
        if (strict || op == LinearOp.NE) return false
        val excess = (activityAt(values) - bound).toDouble()
        return abs(excess) <= rowTolerance * (1.0 + abs(bound.toDouble()))
    }
}
