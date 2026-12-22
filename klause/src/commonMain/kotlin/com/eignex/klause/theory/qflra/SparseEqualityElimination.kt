package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Positive multipliers over input rows whose sum has no terms left and states a false constant inequality.
internal class FalseRowCombination(val rows: IntArray, val multipliers: List<BigFraction>)

internal data class MixedEqualityKey(val terms: List<Pair<Int, BigFraction>>, val bound: BigFraction)

internal fun ExactRationalInequality.isReversed(): Boolean? =
    coefficients.firstOrNull { !it.isZero }?.let { it < BigFraction.ZERO }

internal fun ExactRationalInequality.equalityKey(reversed: Boolean): MixedEqualityKey {
    val terms = columns.indices.filter { !coefficients[it].isZero }.map {
        columns[it] to if (reversed) coefficients[it].negated() else coefficients[it]
    }
    return MixedEqualityKey(terms, if (reversed) rhs.negated() else rhs)
}

// The input rows stating key.terms <= key.bound and its reverse, or -1 where a side is absent.
internal class PairedEquality(val key: MixedEqualityKey) {
    var forward = -1
        private set
    var backward = -1
        private set
    val paired: Boolean get() = forward >= 0 && backward >= 0

    fun cite(row: Int, reversed: Boolean) {
        if (reversed) {
            if (backward < 0) backward = row
        } else if (forward < 0) {
            forward = row
        }
    }
}

internal enum class EliminationOutcome { PIVOT, REDUNDANT, FALSE, DECLINED }

// The pivots subtracted from one row, in order, each by its own scale.
internal class EliminationSteps {
    val pivots = IntArrayList()
    val scales = ArrayList<BigFraction>()

    fun add(pivot: Int, scale: BigFraction) {
        pivots.add(pivot)
        scales += scale
    }
}

internal class EliminatedEquality(
    val equation: ExactRationalInequality,
    val source: PairedEquality,
    val steps: EliminationSteps,
)

internal class EqualityElimination(
    val columns: Int,
    private val work: MixedPointArithmetic,
    private val stop: ExecutionControl,
) {
    private val order = IntArray(columns) { -1 }
    private val eliminated = ArrayList<EliminatedEquality>()

    // The pivot equality whose missing direction kept the last combination from staying positive.
    var blocking: PairedEquality? = null
        private set

    fun hasPivot(column: Int): Boolean = order[column] >= 0

    fun equation(column: Int): ExactRationalInequality? = order[column].takeIf { it >= 0 }?.let {
        eliminated[it].equation
    }

    fun add(pivot: Int, equality: EliminatedEquality) {
        order[pivot] = eliminated.size
        eliminated += equality
    }

    fun combine(row: Int, steps: EliminationSteps): FalseRowCombination? {
        val weights = HashMap<Int, BigFraction>()
        weights[row] = BigFraction.ONE
        return replay(weights, BigFraction.ONE, steps)
    }

    fun combine(equality: PairedEquality, reversed: Boolean, steps: EliminationSteps): FalseRowCombination? {
        val weights = HashMap<Int, BigFraction>()
        blocking = null
        val sign = if (reversed) BigFraction.MINUS_ONE else BigFraction.ONE
        if (!cite(weights, equality, sign)) return null
        return replay(weights, sign, steps)
    }

    // A pivot is subtracted only from rows eliminated after it, so one reverse pass settles every weight.
    private fun replay(
        weights: HashMap<Int, BigFraction>,
        scale: BigFraction,
        steps: EliminationSteps,
    ): FalseRowCombination? {
        val pending = arrayOfNulls<BigFraction>(eliminated.size)
        fun distribute(weight: BigFraction, taken: EliminationSteps): Boolean {
            for (index in 0 until taken.pivots.size) {
                stop.charge(1L)
                val target = order[taken.pivots[index]]
                pending[target] = work.subtractProduct(
                    pending[target] ?: BigFraction.ZERO, weight, taken.scales[index],
                ) ?: return false
            }
            return true
        }
        if (!distribute(scale, steps)) return null
        for (index in eliminated.indices.reversed()) {
            stop.charge(1L)
            if (stop()) return null
            val weight = pending[index]?.takeUnless { it.isZero } ?: continue
            if (!cite(weights, eliminated[index].source, weight)) {
                blocking = eliminated[index].source
                return null
            }
            if (!distribute(weight, eliminated[index].steps)) return null
        }
        val rows = weights.keys.sorted()
        return FalseRowCombination(rows.toIntArray(), rows.map { weights.getValue(it) })
    }

    // An equality enters an inequality combination through whichever of its two rows keeps the weight positive.
    private fun cite(weights: HashMap<Int, BigFraction>, equality: PairedEquality, weight: BigFraction): Boolean {
        val row = if (weight > BigFraction.ZERO) equality.forward else equality.backward
        if (row < 0) return false
        val magnitude = if (weight > BigFraction.ZERO) weight.negated() else weight
        weights[row] = work.subtractProduct(weights[row] ?: BigFraction.ZERO, magnitude, BigFraction.ONE)
            ?: return false
        return true
    }
}

internal class SparseEqualityEliminator(
    private val elimination: EqualityElimination,
    private val work: MixedPointArithmetic,
    private val budget: SparseEliminationBudget,
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)?,
) {
    private val heap = IntMinHeap()

    // What the last eliminated equality subtracted and the constant it left.
    var steps = EliminationSteps()
        private set
    var bound: BigFraction = BigFraction.ZERO
        private set

    fun eliminate(equality: PairedEquality): EliminationOutcome {
        val key = equality.key
        stop.charge(3L * key.terms.size + 1L)
        if (stop()) return EliminationOutcome.DECLINED
        val coefficients = HashMap<Int, BigFraction>(key.terms.size * 2)
        heap.clear()
        for ((column, coefficient) in key.terms) {
            if (coefficient.isZero) continue
            coefficients[column] = coefficient
            heap.push(column)
        }
        steps = EliminationSteps()
        bound = key.bound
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
            if (pivot !in 0 until elimination.columns) return EliminationOutcome.DECLINED
            val previous = elimination.equation(pivot)
            if (previous == null) {
                if (!budget.commitEntries(coefficients.size + 1L)) return EliminationOutcome.DECLINED
                stop.charge(coefficients.size.toLong() * sortLogWeight(coefficients.size) + 1L)
                if (stop()) return EliminationOutcome.DECLINED
                elimination.add(pivot, EliminatedEquality(exactRow(coefficients, bound), equality, steps))
                onStage?.invoke("RECOVERY_EQUALITY_PIVOT")
                return EliminationOutcome.PIVOT
            }
            bound = substitute(pivot, pivotCoefficient, previous, coefficients) ?: return EliminationOutcome.DECLINED
        }
        return if (bound.isZero) EliminationOutcome.REDUNDANT else EliminationOutcome.FALSE
    }

    private fun substitute(
        pivot: Int,
        pivotCoefficient: BigFraction,
        previous: ExactRationalInequality,
        coefficients: HashMap<Int, BigFraction>,
    ): BigFraction? {
        if (!budget.chargeElimination(previous.columns.size + 1L)) return null
        val scale = work.quotient(pivotCoefficient, previous.coefficients.first()) ?: return null
        coefficients.remove(pivot)
        steps.add(pivot, scale)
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

internal class SparseEliminationBudget(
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

internal class IntMinHeap {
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

internal fun sortLogWeight(count: Int): Long = (1 + Int.SIZE_BITS - count.countLeadingZeroBits()).toLong()

internal const val MAX_REPAIR_COLUMNS = 10000
internal const val MAX_REPAIR_ENTRIES = 65536L
private const val MAX_REPAIR_ELIMINATION_WORK = 262144L
