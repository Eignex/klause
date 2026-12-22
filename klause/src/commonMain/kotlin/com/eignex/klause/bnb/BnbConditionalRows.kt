package com.eignex.klause.bnb

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.exactForm
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

// The rows a node LP cannot state from the root on: conditional rows, which bind once their guard is fixed, and
// disequalities, which bind once a branch picks a side.
internal class BnbConditionalRows private constructor(val rows: List<Row>) {

    // `guard` is the literal that imposes the row, `Lit.NONE` for an unconditional disequality.
    class Row(
        val guard: Int,
        val op: LinearOp,
        // The relaxation already carries a big-M row that is tight under the fixed guard.
        val statedByRelaxation: Boolean,
        val columns: IntArray,
        private val coefficients: List<BigFraction>,
        private val bound: BigFraction,
    ) {
        private val approximate = DoubleArray(coefficients.size) { coefficients[it].toDouble() }

        // Without integral terms the two sides of a disequality are not a unit apart.
        val splits: Boolean = op == LinearOp.NE && bound.isInteger && coefficients.all { it.isInteger }

        fun violatedAt(point: DoubleArray): Boolean {
            val target = bound.toDouble()
            var activity = 0.0
            var scale = 1.0 + abs(target)
            for (index in columns.indices) {
                val term = approximate[index] * point[columns[index]]
                activity += term
                scale += abs(term)
            }
            return when (op) {
                LinearOp.LE -> activity > target + ROW_TOL * scale
                LinearOp.GE -> activity < target - ROW_TOL * scale
                LinearOp.EQ -> abs(activity - target) > ROW_TOL * scale
                LinearOp.NE -> abs(activity - target) < SIDE_GAP
            }
        }

        fun scoped(): BnbLocalRow = row(op, bound)

        fun below(): BnbLocalRow = row(LinearOp.LE, bound - BigFraction.ONE)

        fun above(): BnbLocalRow = row(LinearOp.GE, bound + BigFraction.ONE)

        // The driver assigns the row id.
        private fun row(op: LinearOp, rhs: BigFraction): BnbLocalRow {
            val flip = op == LinearOp.GE
            val terms = ExactLpRowTerms.fromColumns(columns) {
                ExactLpNumber.of(if (flip) coefficients[it].negated() else coefficients[it])
            }
            val zero = ExactLpSide(ExactLpNumber.of(0L))
            val slack = ExactLpBounds(lower = zero, upper = if (op == LinearOp.EQ) zero else null)
            return BnbLocalRow(LpScopedRow(0L, terms, ExactLpNumber.of(if (flip) rhs.negated() else rhs),
                ExactLpColumn(slack, integral = false), ExactLpRow(global = false)))
        }
    }

    companion object {
        private const val ROW_TOL = 1e-7
        private const val SIDE_GAP = 0.5

        fun isConditional(factor: Linear): Boolean =
            factor.isImplied || factor.isEquivalent || factor.singleOp == LinearOp.NE

        // Null when stopped. A row over a variable the relaxation has no column for is left to propagation.
        fun of(problem: Problem, relaxation: LpRelaxation, stop: ExecutionControl): BnbConditionalRows? {
            val columns = Columns(problem, relaxation)
            val rows = ArrayList<Row>()
            for (factor in problem.factors) {
                if (stop()) return null
                if (factor !is Linear || !isConditional(factor)) continue
                val form = factor.guardedForm ?: factor.linearForm ?: continue
                for (row in form.rows) {
                    val exact = row.exactForm(problem.numRealVars)
                    val guards = when {
                        factor.isImplied -> listOf(factor.activatorLit to true)
                        row.activator == LinearRow.ALWAYS -> listOf(Lit.NONE to true)
                        else -> listOf(Lit.make(row.activator, true) to true, Lit.make(row.activator, false) to false)
                    }
                    for ((guard, truth) in guards) {
                        val comparison = exact.columnComparison(truth, columns::ofBoolean).integerTightened()
                        columns.row(factor, guard, comparison)?.let(rows::add)
                    }
                }
            }
            return BnbConditionalRows(rows)
        }
    }

    private class Columns(private val problem: Problem, private val relaxation: LpRelaxation) {
        private val realColOf = IntArray(problem.numRealVars) { -1 }.also { map ->
            for (column in relaxation.colRealId.indices) {
                val id = relaxation.colRealId[column]
                if (id >= 0 && relaxation.colRealSign[column] > 0) map[id] = column
            }
        }

        fun ofBoolean(id: Int): Int = problem.numRealVars + problem.numIntVars + id

        fun row(factor: Linear, guard: Int, comparison: ExactComparison): Row? {
            val terms = ArrayList<Pair<Int, BigFraction>>(comparison.ordered.size)
            comparison.ordered.forEach { column, coefficient ->
                val at = when {
                    column < problem.numRealVars -> realColOf[column]
                    column < ofBoolean(0) -> relaxation.intColOf[column - problem.numRealVars]
                    else -> relaxation.boolColOf[column - ofBoolean(0)]
                }
                if (at < 0) return null
                terms.add(at to coefficient)
            }
            if (terms.isEmpty()) return null
            terms.sortBy { it.first }
            return Row(guard, comparison.op, isStated(factor, comparison), IntArray(terms.size) { terms[it].first },
                terms.map { it.second }, comparison.bound)
        }

        private fun isStated(factor: Linear, comparison: ExactComparison): Boolean {
            if (!factor.isIntegerOnly || factor.hasRealStorage || factor.hasWideStorage) return false
            val bounds = problem.intBounds
            comparison.ordered.forEach { column, coefficient ->
                val id = column - problem.numRealVars
                val rising = coefficient > BigFraction.ZERO
                val upper = if (rising) bounds.hasUpper(id) else bounds.hasLower(id)
                val lower = if (rising) bounds.hasLower(id) else bounds.hasUpper(id)
                if ((comparison.op != LinearOp.GE && !upper) || (comparison.op != LinearOp.LE && !lower)) return false
            }
            return true
        }
    }
}
