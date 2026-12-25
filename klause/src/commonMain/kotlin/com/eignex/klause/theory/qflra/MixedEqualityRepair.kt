package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal fun prepareMixedEqualityRepair(
    columns: Int,
    rows: List<ExactRationalInequality>,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)? = null,
    onFalse: ((FalseRowCombination) -> Unit)? = null,
): MixedEqualityRepair? {
    if (columns !in 1..MAX_REPAIR_COLUMNS) {
        onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
        return null
    }
    if (stop()) return null
    val work = MixedPointArithmetic(stop)
    val equalities = collectPairedEqualities(columns, rows, work, stop, onStage) ?: return null
    if (equalities.isEmpty()) {
        onStage?.invoke("RECOVERY_EQUALITY_NO_PAIRS")
        return null
    }
    onStage?.invoke("RECOVERY_EQUALITY_PAIRED")
    if (stop.stoppedAfter(3L * columns + equalities.size.toLong() * sortLogWeight(equalities.size) + 1L)) return null
    equalities.sortBy { it.key.terms.size }
    val elimination = EqualityElimination(columns, work, stop)
    val eliminator = SparseEqualityEliminator(elimination, work, SparseEliminationBudget(stop, onStage), stop, onStage)
    for (equality in equalities) {
        when (eliminator.eliminate(equality)) {
            EliminationOutcome.PIVOT, EliminationOutcome.REDUNDANT -> Unit

            EliminationOutcome.FALSE -> {
                onStage?.invoke("RECOVERY_EQUALITY_FALSE")
                val reversed = eliminator.bound > BigFraction.ZERO
                if (onFalse != null) elimination.combine(equality, reversed, eliminator.steps)?.let(onFalse)
                return null
            }

            EliminationOutcome.DECLINED -> return null
        }
    }
    return MixedEqualityRepair(elimination, stop, onStage, onFalse)
}

private fun collectPairedEqualities(
    columns: Int,
    rows: List<ExactRationalInequality>,
    work: MixedPointArithmetic,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)?,
): ArrayList<PairedEquality>? {
    val directions = HashMap<MixedEqualityKey, PairedEquality>()
    val equalities = ArrayList<PairedEquality>()
    var entries = 0L
    for ((index, row) in rows.withIndex()) {
        stop.charge(4L * row.columns.size + 3L)
        entries += row.columns.size + 1L
        if (entries > MAX_REPAIR_ENTRIES) {
            onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
            return null
        }
        if (stop()) return null
        if (row.columns.any { it !in 0 until columns }) return null
        if (!row.coefficients.all(work::admitted) || !work.admitted(row.rhs)) return null
        if (row.strict) continue
        val reversed = row.isReversed() ?: continue
        val key = row.equalityKey(reversed)
        val pair = directions.getOrPut(key) { PairedEquality(key) }
        val alreadyPaired = pair.paired
        pair.cite(index, reversed)
        if (pair.paired && !alreadyPaired) equalities += pair
    }
    return equalities
}

internal class MixedEqualityRepair(
    private val elimination: EqualityElimination,
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)?,
    private val onFalse: ((FalseRowCombination) -> Unit)? = null,
) {
    private val work = MixedPointArithmetic(stop)

    fun point(guess: List<BigFraction>): List<BigFraction>? {
        stop.charge(2L * guess.size)
        if (guess.size != elimination.columns || stop() || !guess.all(work::admitted)) return null
        val point = guess.toMutableList()
        for (pivot in (0 until elimination.columns).reversed()) {
            if (stop.stoppedAfter()) return null
            val equation = elimination.equation(pivot) ?: continue
            var value = equation.rhs
            for (index in 1 until equation.columns.size) {
                value = work.subtractProduct(value, equation.coefficients[index], point[equation.columns[index]])
                    ?: return null
            }
            point[pivot] = work.quotient(value, equation.coefficients.first()) ?: return null
        }
        return point.takeUnless { stop() }?.also { onStage?.invoke("RECOVERY_EQUALITY_RECONSTRUCTED") }
    }

    fun completePoint(
        rows: List<ExactRationalInequality>,
        realCompletion: ((Int, List<ExactRationalInequality>, ExecutionControl) -> List<BigFraction>?)?,
    ): List<BigFraction>? {
        val residual = ArrayList<ExactRationalInequality>()
        val budget = SparseEliminationBudget(stop, onStage)
        val heap = IntMinHeap()
        for ((index, row) in rows.withIndex()) {
            if (!reduceRow(index, row, residual, budget, heap)) return null
        }
        val free = if (residual.isEmpty()) {
            List(elimination.columns) { BigFraction.ZERO }
        } else {
            realCompletion?.invoke(elimination.columns, residual, stop) ?: return null
        }
        if (stop()) return null
        onStage?.invoke("RECOVERY_EQUALITY_FREE_POINT")
        return point(free)
    }

    private fun reduceRow(
        source: Int,
        row: ExactRationalInequality,
        residual: ArrayList<ExactRationalInequality>,
        budget: SparseEliminationBudget,
        heap: IntMinHeap,
    ): Boolean {
        if (stop.stoppedAfter(3L * row.columns.size + 1L)) return false
        val coefficients = HashMap<Int, BigFraction>(row.columns.size * 2)
        heap.clear()
        for (index in row.columns.indices) {
            val column = row.columns[index]
            val coefficient = row.coefficients[index]
            if (coefficient.isZero) continue
            coefficients[column] = coefficient
            if (elimination.hasPivot(column)) heap.push(column)
        }
        var bound = row.rhs
        val steps = EliminationSteps()
        var lastPivot = -1
        while (!heap.isEmpty()) {
            val pivot = heap.popMin()
            if (pivot == lastPivot) continue
            lastPivot = pivot
            val coefficient = coefficients.remove(pivot) ?: continue
            if (coefficient.isZero) continue
            val equation = elimination.equation(pivot) ?: continue
            if (!budget.chargeElimination(equation.columns.size + 1L)) return false
            val scale = work.quotient(coefficient, equation.coefficients.first()) ?: return false
            steps.add(pivot, scale)
            bound = work.subtractProduct(bound, scale, equation.rhs) ?: return false
            for (index in 1 until equation.columns.size) {
                val column = equation.columns[index]
                val value = work.subtractProduct(
                    coefficients[column] ?: BigFraction.ZERO, scale, equation.coefficients[index],
                ) ?: return false
                if (value.isZero) {
                    coefficients.remove(column)
                } else if (coefficients.put(column, value) == null) {
                    if (elimination.hasPivot(column)) heap.push(column)
                    if (!budget.admitsFill(coefficients.size + 1L)) return false
                }
            }
        }
        if (coefficients.isEmpty()) {
            if (if (row.strict) BigFraction.ZERO >= bound else BigFraction.ZERO > bound) {
                onStage?.invoke("RECOVERY_EQUALITY_RESIDUAL_FALSE")
                if (onFalse != null) elimination.combine(source, steps)?.let(onFalse)
                return false
            }
            return true
        }
        if (!budget.commitEntries(coefficients.size + 1L)) return false
        if (stop.stoppedAfter(coefficients.size.toLong() * sortLogWeight(coefficients.size) + 1L)) return false
        residual += exactRow(coefficients, bound, row.strict)
        return true
    }
}
