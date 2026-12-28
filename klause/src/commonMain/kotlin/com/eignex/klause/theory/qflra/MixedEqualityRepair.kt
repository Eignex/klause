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
    if (columns < 1) {
        onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
        return null
    }
    if (stop()) return null
    val work = MixedPointArithmetic(stop)
    val equalities = collectPairedEqualities(columns, rows, work, stop) ?: return null
    if (equalities.isEmpty()) {
        onStage?.invoke("RECOVERY_EQUALITY_NO_PAIRS")
        return null
    }
    onStage?.invoke("RECOVERY_EQUALITY_PAIRED")
    if (stop.stoppedAfter(3L * columns + equalities.size.toLong() * sortLogWeight(equalities.size) + 1L)) return null
    equalities.sortBy { it.key.terms.size }
    val elimination = EqualityElimination(columns, work, stop)
    val eliminator = SparseEqualityEliminator(elimination, work, stop, onStage)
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
): ArrayList<PairedEquality>? {
    val directions = HashMap<MixedEqualityKey, PairedEquality>()
    val equalities = ArrayList<PairedEquality>()
    for ((index, row) in rows.withIndex()) {
        if (stop.stoppedAfter(4L * row.columns.size + 3L)) return null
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
        val eliminator = SparseEqualityEliminator(elimination, work, stop, pivotsOnly = true)
        for ((index, row) in rows.withIndex()) {
            if (!reduceRow(index, row, residual, eliminator)) return null
        }
        val free = if (residual.isEmpty()) {
            if (stop.stoppedAfter(elimination.columns.toLong())) return null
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
        eliminator: SparseEqualityEliminator,
    ): Boolean {
        if (!eliminator.start(row.columns.size, row.rhs)) return false
        for (index in row.columns.indices) eliminator.enter(row.columns[index], row.coefficients[index])
        eliminator.clearPivots() ?: return false
        val coefficients = eliminator.coefficients
        val bound = eliminator.bound
        if (coefficients.isEmpty()) {
            if (if (row.strict) BigFraction.ZERO >= bound else BigFraction.ZERO > bound) {
                onStage?.invoke("RECOVERY_EQUALITY_RESIDUAL_FALSE")
                if (onFalse != null) elimination.combine(source, eliminator.steps)?.let(onFalse)
                return false
            }
            return true
        }
        if (stop.stoppedAfter((coefficients.size.toLong() + 1L) * (sortLogWeight(coefficients.size) + 1L))) {
            return false
        }
        residual += exactRow(coefficients, bound, row.strict)
        return true
    }
}
