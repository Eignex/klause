package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactRationalFeasibilityModel
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.simplex.exact.RationalFeasibility
import com.eignex.klause.simplex.exact.bigRationalMinimum
import com.eignex.klause.simplex.exact.bigRationalOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal sealed interface LpReferenceResult {
    class Feasible(val witness: List<BigFraction>, val objective: LpReferenceObjective) : LpReferenceResult

    data object Infeasible : LpReferenceResult

    class Declined(val reason: LpReferenceDecline) : LpReferenceResult
}

internal enum class LpReferenceDecline {
    CANCELLED_OR_PIVOT_LIMIT,
    NON_FINITE_INPUT,
}

internal sealed interface LpReferenceObjective {
    class Bound(val lower: BigFraction, val attained: Boolean) : LpReferenceObjective

    data object Unbounded : LpReferenceObjective
}

internal class LpReferenceAdapter(
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val maxPivots: Int = Int.MAX_VALUE,
) {
    fun solve(model: LpModel, enforcedRows: BooleanArray? = null): LpReferenceResult {
        val data = exactData(model, enforcedRows)
            ?: return LpReferenceResult.Declined(LpReferenceDecline.NON_FINITE_INPUT)
        val referenceModel = ExactRationalFeasibilityModel(model.n, data.rows, List(model.n) { null })
        val feasibility = bigRationalOutcome(referenceModel, cancellation, maxPivots)
        when (feasibility.feasibility) {
            RationalFeasibility.INFEASIBLE -> return LpReferenceResult.Infeasible

            RationalFeasibility.UNKNOWN -> return interrupted()

            RationalFeasibility.FEASIBLE -> Unit
        }
        val feasibleShifted = checkNotNull(feasibility.witness)
        check(data.accepts(feasibleShifted)) { "exact feasibility returned an infeasible witness" }

        val optimum = bigRationalMinimum(referenceModel, data.costs, cancellation, maxPivots)
        when (optimum.feasibility) {
            RationalFeasibility.INFEASIBLE -> error("exact optimization contradicted exact feasibility")
            RationalFeasibility.UNKNOWN -> return interrupted()
            RationalFeasibility.FEASIBLE -> Unit
        }
        if (optimum.unbounded) {
            return LpReferenceResult.Feasible(
                data.unshift(feasibleShifted),
                LpReferenceObjective.Unbounded,
            )
        }

        val shiftedInfimum = checkNotNull(optimum.infimum)
        val attainment = bigRationalOutcome(data.withObjectiveEquality(shiftedInfimum), cancellation, maxPivots)
        val attainedShifted = when (attainment.feasibility) {
            RationalFeasibility.FEASIBLE -> checkNotNull(attainment.witness)
            RationalFeasibility.INFEASIBLE -> null
            RationalFeasibility.UNKNOWN -> return interrupted()
        }
        if (attainedShifted != null) {
            check(data.accepts(attainedShifted)) { "exact attainment returned an infeasible witness" }
            check(data.objective(attainedShifted) == shiftedInfimum) {
                "exact attainment witness misses the imposed objective"
            }
        }
        val witness = attainedShifted ?: feasibleShifted
        return LpReferenceResult.Feasible(
            data.unshift(witness),
            LpReferenceObjective.Bound(
                shiftedInfimum + data.objectiveConstant,
                attained = attainedShifted != null,
            ),
        )
    }

    fun acceptsExact(model: LpModel, witness: List<BigFraction>): Boolean? {
        if (witness.size != model.n) return false
        val data = exactData(model, enforcedRows = null) ?: return null
        return data.accepts(
            witness.mapIndexed { column, value -> value - data.shifts[column] },
        )
    }

    fun exactObjective(model: LpModel, witness: List<BigFraction>): BigFraction? {
        if (witness.size != model.n) return null
        val data = exactData(model, enforcedRows = null) ?: return null
        return data.objective(
            witness.mapIndexed { column, value -> value - data.shifts[column] },
        ) + data.objectiveConstant
    }

    private fun interrupted(): LpReferenceResult.Declined =
        LpReferenceResult.Declined(LpReferenceDecline.CANCELLED_OR_PIVOT_LIMIT)
}

private class ExactModelData(
    val costs: List<BigFraction>,
    val shifts: List<BigFraction>,
    val objectiveConstant: BigFraction,
    val rows: List<ExactRationalInequality>,
) {
    fun unshift(witness: List<BigFraction>): List<BigFraction> =
        witness.mapIndexed { column, value -> value + shifts[column] }

    fun accepts(witness: List<BigFraction>): Boolean {
        if (witness.size != costs.size) return false
        if (witness.any { it < BigFraction.ZERO }) return false
        return rows.all { row ->
            var activity = BigFraction.ZERO
            for (entry in row.columns.indices) {
                activity += witness[row.columns[entry]] * row.coefficients[entry]
            }
            if (row.strict) activity < row.rhs else activity <= row.rhs
        }
    }

    fun objective(witness: List<BigFraction>): BigFraction =
        witness.foldIndexed(BigFraction.ZERO) { column, total, value -> total + costs[column] * value }

    fun withObjectiveEquality(infimum: BigFraction): ExactRationalFeasibilityModel {
        val columns = costs.indices.filter { !costs[it].isZero }.toIntArray()
        val coefficients = columns.map(costs::get)
        val equality = listOf(
            ExactRationalInequality(columns, coefficients, infimum),
            ExactRationalInequality(columns, coefficients.map(BigFraction::negated), infimum.negated()),
        )
        return ExactRationalFeasibilityModel(costs.size, rows + equality, List(costs.size) { null })
    }
}

private fun exactData(model: LpModel, enforcedRows: BooleanArray?): ExactModelData? {
    require(enforcedRows == null || enforcedRows.size == model.m) {
        "active row mask has ${enforcedRows?.size} entries for ${model.m} rows"
    }
    val view = model.doubleView
    val costs = if (view == null) {
        List(model.n) { BigFraction.ofLong(model.cost[it]) }
    } else {
        view.cost.take(model.n).exact() ?: return null
    }
    val shifts = if (view == null) {
        List(model.n) { BigFraction.ofLong(model.loShift[it]) }
    } else {
        view.loShift.toList().exact() ?: return null
    }
    val objectiveConstant = if (view == null) {
        BigFraction.ofLong(model.objConstant)
    } else {
        BigFraction.ofDouble(view.objConstant) ?: return null
    }
    val rhs = if (view == null) {
        List(model.m) { BigFraction.ofLong(model.rhs[it]) }
    } else {
        view.rhs.toList().exact() ?: return null
    }
    val allLower = if (view == null) {
        List(model.numVars) { BigFraction.ofLong(model.lower[it]) }
    } else {
        view.lower.toList().exact() ?: return null
    }
    val allUpper = if (view == null) {
        List(model.numVars) { BigFraction.ofLong(model.upper[it]) }
    } else {
        view.upper.toList().exact() ?: return null
    }
    if ((0 until model.n).any { !model.hasFiniteLower(it) }) return null
    val effectiveShifts = List(model.n) { column -> shifts[column] + allLower[column] }
    var effectiveConstant = objectiveConstant
    for (column in 0 until model.n) {
        effectiveConstant += costs[column] * allLower[column]
    }
    val shiftedRhs = rhs.toMutableList()
    val rowColumns = Array(model.m) { ArrayList<Int>() }
    val rowCoefficients = Array(model.m) { ArrayList<BigFraction>() }
    for (column in 0 until model.n) {
        val from = view?.colPtr?.get(column) ?: model.csc.colPtr[column]
        val until = view?.colPtr?.get(column + 1) ?: model.csc.colPtr[column + 1]
        for (entry in from until until) {
            val row = view?.rowIdx?.get(entry) ?: model.csc.rowIdx[entry]
            val coefficient = if (view == null) {
                BigFraction.ofLong(model.csc.colVal[entry])
            } else {
                BigFraction.ofDouble(view.colVal[entry]) ?: return null
            }
            if (!coefficient.isZero) {
                rowColumns[row].add(column)
                rowCoefficients[row].add(coefficient)
                shiftedRhs[row] -= coefficient * allLower[column]
            }
        }
    }
    val rows = ArrayList<ExactRationalInequality>(2 * model.m)
    for (row in 0 until model.m) {
        if (enforcedRows?.get(row) == false) continue
        val columns = rowColumns[row].toIntArray()
        val coefficients = rowCoefficients[row].toList()
        rows.add(ExactRationalInequality(columns, coefficients, shiftedRhs[row], model.rowStrict[row]))
        val slack = model.n + row
        if (model.hasFiniteUpper(slack)) {
            rows.add(
                ExactRationalInequality(
                    columns,
                    coefficients.map(BigFraction::negated),
                    allUpper[slack] - shiftedRhs[row],
                ),
            )
        }
    }
    // The reference cannot refute a model through a column bound, so upper bounds become rows.
    for (column in 0 until model.n) {
        if (model.hasFiniteUpper(column)) {
            rows.add(
                ExactRationalInequality(
                    intArrayOf(column),
                    listOf(BigFraction.ONE),
                    allUpper[column] - allLower[column],
                ),
            )
        }
    }
    return ExactModelData(costs, effectiveShifts, effectiveConstant, rows)
}

private fun List<Double>.exact(): List<BigFraction>? {
    val values = ArrayList<BigFraction>(size)
    for (value in this) values.add(BigFraction.ofDouble(value) ?: return null)
    return values
}
