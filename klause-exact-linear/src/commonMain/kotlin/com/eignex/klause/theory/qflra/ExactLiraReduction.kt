package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.linear.asFraction
import com.eignex.klause.ir.linear.exactColumnLower
import com.eignex.klause.ir.linear.exactColumnUpper
import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.lp.ExactMixedEchelonHermite
import com.eignex.klause.lp.ExactMixedTriangularBounds
import com.eignex.klause.lp.SourceLp
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.closeSourceLpOwners
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.exactMixedEchelonHermite
import com.eignex.klause.lp.exactMixedTriangularBounds
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.lp.sourceDoubleBoundedSplit
import com.eignex.klause.lp.sourceEqualityRows
import com.eignex.klause.simplex.exact.ExactDoubleBoundedSplit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.sortedRowColumns
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus

internal sealed interface ExactLiraReduction {
    data object Infeasible : ExactLiraReduction

    class Bounded(
        val system: ExactMixedEchelonHermite,
        val bounds: ExactMixedTriangularBounds,
        val unboundedRows: List<ExactRationalInequality>,
        val sourceRows: List<ExactRationalInequality>,
        val budget: SourceLpBudget,
    ) : ExactLiraReduction,
        AutoCloseable {
        val solver = ExactReducedLiraSystem(this)
        var extension: SourceLp? = null

        override fun close() {
            closeSourceLpOwners(listOfNotNull(solver, extension))
        }
    }

    data object Interrupted : ExactLiraReduction
}

// The Double-Bounded Reduction of a conjunction. When it does not finish, the equalities alone can still refute it.
internal fun reduceToBounded(
    rows: List<ExactRationalInequality>,
    realColumns: Int,
    integerColumns: Int,
    funding: LatticeReductionFunding,
    cancellation: ExecutionControl,
): ExactLiraReduction {
    fun reduce(subset: List<ExactRationalInequality>, budget: SourceLpBudget): ExactLiraReduction =
        reduceRows(subset, realColumns, integerColumns, budget, funding.searchBudget, cancellation)

    return funding.attempt({ budget -> reduce(rows, budget) }) { budget ->
        val equalities = sourceEqualityRows(rows, realColumns + integerColumns, budget, cancellation)
        if (equalities.isNullOrEmpty() || equalities.size == rows.size) return@attempt ExactLiraReduction.Interrupted
        val subset = reduce(equalities, budget)
        (subset as? ExactLiraReduction.Bounded)?.close()
        if (subset == ExactLiraReduction.Infeasible && !cancellation()) subset else ExactLiraReduction.Interrupted
    }
}

private fun reduceRows(
    rows: List<ExactRationalInequality>,
    realColumns: Int,
    integerColumns: Int,
    budget: SourceLpBudget,
    searchBudget: SourceLpBudget,
    cancellation: ExecutionControl,
): ExactLiraReduction = budget.run(rows, realColumns + integerColumns, cancellation) { token ->
    when (val split = sourceDoubleBoundedSplit(rows, realColumns + integerColumns, budget, token)) {
        ExactDoubleBoundedSplit.Infeasible -> ExactLiraReduction.Infeasible

        ExactDoubleBoundedSplit.Unknown -> ExactLiraReduction.Interrupted

        is ExactDoubleBoundedSplit.Split -> {
            val system = exactMixedEchelonHermite(split.bounded, realColumns, integerColumns, budget.metered(token))
                ?: return@run ExactLiraReduction.Interrupted
            val bounds = exactMixedTriangularBounds(system)
            if (bounds.inconsistent) {
                ExactLiraReduction.Infeasible
            } else {
                ExactLiraReduction.Bounded(system, bounds, split.unbounded.map(rows::get), rows, searchBudget)
            }
        }
    }
} ?: ExactLiraReduction.Interrupted

// The bounded phase of the Double-Bounded Reduction in mixed-echelon/Hermite coordinates; M. Bromberger,
// "A Reduction from Unbounded Linear Mixed Arithmetic Problems into Bounded Problems", IJCAR 2018,
// https://doi.org/10.1007/978-3-319-94205-6_22. Only nonzero integer columns are branched (Lemma 8 makes
// them finite); zero columns are filled by `Bounded.extend` after the bounded witness is found.
internal class ExactReducedLiraSystem(private val reduction: ExactLiraReduction.Bounded) : AutoCloseable {
    private val realColumns = reduction.system.realColumns
    private val integerColumns = reduction.system.integerColumns
    private val columns = realColumns + integerColumns

    private fun isBounded(): Boolean = (0 until integerColumns).all { integer ->
        if (!reduction.system.boundedColumn(realColumns + integer)) {
            true
        } else {
            reduction.bounds.integerLower[integer] != null && reduction.bounds.integerUpper[integer] != null
        }
    }

    private fun boundedRows(): List<ExactRationalInequality> {
        val rows = ArrayList<ExactRationalInequality>(reduction.system.rows.size * 2 + integerColumns * 2)
        for (row in reduction.system.rows) {
            val columns = sortedRowColumns(row.coefficients)
            val coefficients = List(columns.size) { row.coefficients.getValue(columns[it]) }
            rows.add(ExactRationalInequality(columns, coefficients, row.upper, row.upperStrict))
            rows.add(ExactRationalInequality(columns, coefficients.map { it.negated() }, row.lower.negated()))
        }
        for (integer in 0 until integerColumns) {
            val column = realColumns + integer
            if (!reduction.system.boundedColumn(column)) continue
            reduction.bounds.integerLower[integer]?.let { rows += exactColumnLower(column, it.asFraction()) }
            reduction.bounds.integerUpper[integer]?.let { rows += exactColumnUpper(column, it.asFraction()) }
        }
        return rows
    }

    private val owner = SourceLp(boundedRows(), columns, reduction.budget)

    override fun close() = owner.close()

    private fun fractionalInteger(values: List<BigFraction>): Int? = (0 until integerColumns).firstOrNull { integer ->
        reduction.system.boundedColumn(realColumns + integer) && !values[realColumns + integer].isInteger
    }

    fun solve(cancellation: ExecutionControl): ExactReducedSearchResult =
        reduction.budget.run(reduction.sourceRows, columns, cancellation) { token ->
            if (!isBounded()) return@run ExactReducedSearchResult.Interrupted
            val outcome = owner.solve(token) ?: return@run ExactReducedSearchResult.Interrupted
            if (outcome.verdict == LpVerdict.INFEASIBLE) return@run ExactReducedSearchResult.Infeasible
            val values = outcome.exactPrimal?.take(columns) ?: return@run ExactReducedSearchResult.Interrupted
            val integer = fractionalInteger(values)
            if (integer != null) {
                return@run ExactReducedSearchResult.Split(integer, values[realColumns + integer].floorInteger())
            }
            reduction.extend(values, token)?.let(ExactReducedSearchResult::Found)
                ?: ExactReducedSearchResult.Interrupted
        } ?: ExactReducedSearchResult.Interrupted
}

internal sealed interface ExactReducedSearchResult {
    data class Found(val sourceValues: List<BigFraction>) : ExactReducedSearchResult
    data class Split(val integer: Int, val floor: BigInt) : ExactReducedSearchResult
    data object Infeasible : ExactReducedSearchResult
    data object Interrupted : ExactReducedSearchResult
}

private fun ExactLiraReduction.Bounded.extend(
    transformed: List<BigFraction>,
    cancellation: ExecutionControl,
): List<BigFraction>? {
    return budget.run(
        unboundedRows,
        system.realColumns + system.integerColumns,
        cancellation,
    ) { token ->
        val realFree = (0 until system.realColumns).filterNot(system::boundedColumn)
        val integerFree = (0 until system.integerColumns).filterNot { integer ->
            system.boundedColumn(system.realColumns + integer)
        }.map { integer -> system.realColumns + integer }
        val free = realFree + integerFree
        val compact = free.withIndex().associate { (index, column) -> column to index }
        val extensionRows = unboundedRows.map { source ->
            if (token()) return@run null
            val transformedRow = system.transform(source)
            var rhs = transformedRow.rhs
            val coefficients = HashMap<Int, BigFraction>()
            for (entry in transformedRow.columns.indices) {
                if (token()) return@run null
                val column = transformedRow.columns[entry]
                val coefficient = transformedRow.coefficients[entry]
                val target = compact[column]
                if (target == null) {
                    rhs -= coefficient * transformed[column]
                } else {
                    coefficients[target] = coefficient
                }
            }
            exactRow(coefficients, rhs, transformedRow.strict)
        }
        val half = BigFraction.of(1L, 2L)
        val shifted = extensionRows.map { row ->
            if (token()) return@run null
            var norm = BigFraction.ZERO
            for (i in row.columns.indices) {
                if (token()) return@run null
                if (row.columns[i] >= realFree.size) {
                    val value = row.coefficients[i]
                    norm += value.abs()
                }
            }
            ExactRationalInequality(row.columns, row.coefficients, row.rhs - half * norm, row.strict)
        }
        val owner = extension ?: SourceLp(shifted, free.size, budget).also { extension = it }
        val point = owner.solve(token, rhs = shifted.map { it.rhs })?.exactPrimal?.take(free.size) ?: return@run null
        val extension = point.mapIndexed { index, value ->
            if (token()) return@run null
            if (index < realFree.size) value else {
                val shiftedValue = value + half
                shiftedValue.floor()
            }
        }
        if (!extension.satisfiesSourceRows(extensionRows, token)) return@run null
        val completed = transformed.toMutableList()
        for ((index, column) in free.withIndex()) completed[column] = extension[index]
        if (token()) return@run null
        val recovered = system.recover(completed)
        recovered.takeIf { values -> values.satisfiesSourceRows(sourceRows, token) }
    }
}
