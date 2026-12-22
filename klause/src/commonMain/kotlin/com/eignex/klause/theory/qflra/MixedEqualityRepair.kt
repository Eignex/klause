package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun prepareMixedEqualityRepair(
    columns: Int,
    rows: List<ExactRationalInequality>,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)? = null,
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
    stop.charge(3L * columns + equalities.size.toLong() * sortLogWeight(equalities.size) + 1L)
    if (stop()) return null
    equalities.sortBy { it.terms.size }
    val pivots = arrayOfNulls<ExactRationalInequality>(columns)
    val eliminator = SparseEqualityEliminator(pivots, work, SparseEliminationBudget(stop, onStage), stop, onStage)
    for (equality in equalities) {
        if (!eliminator.eliminate(equality)) return null
    }
    return MixedEqualityRepair(pivots, stop, onStage)
}

private fun collectPairedEqualities(
    columns: Int,
    rows: List<ExactRationalInequality>,
    work: MixedPointArithmetic,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)?,
): ArrayList<MixedEqualityKey>? {
    val directions = HashMap<MixedEqualityKey, Int>()
    val equalities = ArrayList<MixedEqualityKey>()
    var entries = 0L
    for (row in rows) {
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
        val first = row.coefficients.firstOrNull { !it.isZero } ?: continue
        val reversed = first < BigFraction.ZERO
        val terms = row.columns.indices.filter { !row.coefficients[it].isZero }.map {
            row.columns[it] to if (reversed) row.coefficients[it].negated() else row.coefficients[it]
        }
        val key = MixedEqualityKey(terms, if (reversed) row.rhs.negated() else row.rhs)
        val previous = directions[key] ?: 0
        val next = previous or if (reversed) 2 else 1
        directions[key] = next
        if (next == 3 && previous != 3) equalities += key
    }
    return equalities
}

private class SparseEqualityEliminator(
    private val pivots: Array<ExactRationalInequality?>,
    private val work: MixedPointArithmetic,
    private val budget: SparseEliminationBudget,
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)?,
) {
    private val heap = IntMinHeap()

    fun eliminate(equality: MixedEqualityKey): Boolean {
        stop.charge(3L * equality.terms.size + 1L)
        if (stop()) return false
        val coefficients = HashMap<Int, BigFraction>(equality.terms.size * 2)
        heap.clear()
        for ((column, coefficient) in equality.terms) {
            if (coefficient.isZero) continue
            coefficients[column] = coefficient
            heap.push(column)
        }
        var bound = equality.bound
        var lastPivot = -1
        while (!heap.isEmpty()) {
            val pivot = heap.popMin()
            if (pivot == lastPivot) continue
            lastPivot = pivot
            val pivotCoefficient = coefficients[pivot] ?: continue
            if (pivotCoefficient.isZero) {
                coefficients.remove(pivot)
                continue
            }
            if (pivot !in pivots.indices) return false
            val previous = pivots[pivot]
            if (previous == null) {
                if (!budget.commitEntries(coefficients.size + 1L)) return false
                stop.charge(coefficients.size.toLong() * sortLogWeight(coefficients.size) + 1L)
                if (stop()) return false
                pivots[pivot] = exactRow(coefficients, bound)
                onStage?.invoke("RECOVERY_EQUALITY_PIVOT")
                return true
            }
            bound = substitute(pivot, pivotCoefficient, previous, coefficients, bound) ?: return false
        }
        return !coefficients.isEmpty() || bound.isZero
    }

    private fun substitute(
        pivot: Int,
        pivotCoefficient: BigFraction,
        previous: ExactRationalInequality,
        coefficients: HashMap<Int, BigFraction>,
        bound: BigFraction,
    ): BigFraction? {
        if (!budget.chargeElimination(previous.columns.size + 1L)) return null
        val scale = work.quotient(pivotCoefficient, previous.coefficients.first()) ?: return null
        coefficients.remove(pivot)
        val nextBound = work.subtractProduct(bound, scale, previous.rhs) ?: return null
        for (index in 1 until previous.columns.size) {
            val column = previous.columns[index]
            val value = work.subtractProduct(
                coefficients[column] ?: BigFraction.ZERO, scale, previous.coefficients[index],
            ) ?: return null
            if (value.isZero) {
                coefficients.remove(column)
            } else if (coefficients.put(column, value) == null) {
                heap.push(column)
                if (!budget.admitsFill(coefficients.size + 1L)) return null
            }
        }
        return nextBound
    }
}

internal class MixedEqualityRepair(
    private val pivots: Array<ExactRationalInequality?>,
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)?,
) {
    private val work = MixedPointArithmetic(stop)

    fun point(guess: List<BigFraction>): List<BigFraction>? {
        stop.charge(2L * guess.size)
        if (guess.size != pivots.size || stop() || !guess.all(work::admitted)) return null
        val point = guess.toMutableList()
        for (pivot in pivots.indices.reversed()) {
            stop.charge(1L)
            if (stop()) return null
            val equation = pivots[pivot] ?: continue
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
        for (row in rows) {
            if (!reduceRow(row, residual, budget, heap)) return null
        }
        val free = if (residual.isEmpty()) {
            List(pivots.size) { BigFraction.ZERO }
        } else {
            realCompletion?.invoke(pivots.size, residual, stop) ?: return null
        }
        if (stop()) return null
        onStage?.invoke("RECOVERY_EQUALITY_FREE_POINT")
        return point(free)
    }

    private fun reduceRow(
        row: ExactRationalInequality,
        residual: ArrayList<ExactRationalInequality>,
        budget: SparseEliminationBudget,
        heap: IntMinHeap,
    ): Boolean {
        stop.charge(3L * row.columns.size + 1L)
        if (stop()) return false
        val coefficients = HashMap<Int, BigFraction>(row.columns.size * 2)
        heap.clear()
        for (index in row.columns.indices) {
            val column = row.columns[index]
            val coefficient = row.coefficients[index]
            if (coefficient.isZero) continue
            coefficients[column] = coefficient
            if (pivots[column] != null) heap.push(column)
        }
        var bound = row.rhs
        var lastPivot = -1
        while (!heap.isEmpty()) {
            val pivot = heap.popMin()
            if (pivot == lastPivot) continue
            lastPivot = pivot
            val coefficient = coefficients.remove(pivot) ?: continue
            if (coefficient.isZero) continue
            val equation = pivots[pivot] ?: continue
            if (!budget.chargeElimination(equation.columns.size + 1L)) return false
            val scale = work.quotient(coefficient, equation.coefficients.first()) ?: return false
            bound = work.subtractProduct(bound, scale, equation.rhs) ?: return false
            for (index in 1 until equation.columns.size) {
                val column = equation.columns[index]
                val value = work.subtractProduct(
                    coefficients[column] ?: BigFraction.ZERO, scale, equation.coefficients[index],
                ) ?: return false
                if (value.isZero) {
                    coefficients.remove(column)
                } else if (coefficients.put(column, value) == null) {
                    if (pivots[column] != null) heap.push(column)
                    if (!budget.admitsFill(coefficients.size + 1L)) return false
                }
            }
        }
        if (coefficients.isEmpty()) {
            if (if (row.strict) BigFraction.ZERO >= bound else BigFraction.ZERO > bound) {
                onStage?.invoke("RECOVERY_EQUALITY_RESIDUAL_FALSE")
                return false
            }
            return true
        }
        if (!budget.commitEntries(coefficients.size + 1L)) return false
        stop.charge(coefficients.size.toLong() * sortLogWeight(coefficients.size) + 1L)
        if (stop()) return false
        residual += exactRow(coefficients, bound, row.strict)
        return true
    }
}

private class SparseEliminationBudget(
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)?,
) {
    private var entries = 0L
    private var eliminationWork = 0L

    fun admitsFill(pendingEntries: Long): Boolean {
        if (entries + pendingEntries > MAX_REPAIR_ENTRIES) {
            onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
            return false
        }
        return true
    }

    fun commitEntries(added: Long): Boolean {
        entries += added
        if (entries > MAX_REPAIR_ENTRIES) {
            onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
            return false
        }
        return true
    }

    fun chargeElimination(units: Long): Boolean {
        eliminationWork += units
        stop.charge(units)
        if (eliminationWork > MAX_REPAIR_ELIMINATION_WORK) {
            onStage?.invoke("RECOVERY_EQUALITY_LIMIT")
            return false
        }
        return !stop()
    }
}

private class IntMinHeap {
    private var data = IntArray(16)
    private var size = 0

    fun isEmpty(): Boolean = size == 0

    fun clear() {
        size = 0
    }

    fun push(value: Int) {
        if (size == data.size) data = data.copyOf(data.size * 2)
        var index = size++
        while (index > 0) {
            val parent = (index - 1) ushr 1
            val parentValue = data[parent]
            if (parentValue <= value) break
            data[index] = parentValue
            index = parent
        }
        data[index] = value
    }

    fun popMin(): Int {
        val min = data[0]
        val last = data[--size]
        if (size > 0) {
            var index = 0
            val half = size ushr 1
            while (index < half) {
                var child = (index shl 1) + 1
                var childValue = data[child]
                val right = child + 1
                if (right < size && data[right] < childValue) {
                    child = right
                    childValue = data[right]
                }
                if (last <= childValue) break
                data[index] = childValue
                index = child
            }
            data[index] = last
        }
        return min
    }
}

private fun sortLogWeight(count: Int): Long = (1 + Int.SIZE_BITS - count.countLeadingZeroBits()).toLong()

private data class MixedEqualityKey(val terms: List<Pair<Int, BigFraction>>, val bound: BigFraction)

private const val MAX_REPAIR_COLUMNS = 10000
private const val MAX_REPAIR_ENTRIES = 65536L
private const val MAX_REPAIR_ELIMINATION_WORK = 262144L
