package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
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
        if (stop.stoppedAfter(eliminated.size.toLong() + 1L)) return null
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
            if (stop.stoppedAfter()) return null
            val weight = pending[index]?.takeUnless { it.isZero } ?: continue
            if (!cite(weights, eliminated[index].source, weight)) {
                blocking = eliminated[index].source
                return null
            }
            if (!distribute(weight, eliminated[index].steps)) return null
        }
        if (stop.stoppedAfter(weights.size.toLong() * sortLogWeight(weights.size) + 1L)) return null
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

// With pivotsOnly the columns without a pivot equality stay in the row, which is reduced but never becomes a pivot.
internal class SparseEqualityEliminator(
    private val elimination: EqualityElimination,
    private val work: MixedPointArithmetic,
    private val stop: ExecutionControl,
    private val onStage: ((String) -> Unit)? = null,
    private val pivotsOnly: Boolean = false,
) {
    private val heap = IntMinHeap()

    // What is left of the row last entered, and what was subtracted from it.
    var coefficients = HashMap<Int, BigFraction>()
        private set
    var steps = EliminationSteps()
        private set
    var bound: BigFraction = BigFraction.ZERO
        private set

    fun start(terms: Int, rhs: BigFraction): Boolean {
        if (stop.stoppedAfter(3L * terms + 1L)) return false
        coefficients = HashMap(terms * 2)
        heap.clear()
        steps = EliminationSteps()
        bound = rhs
        return true
    }

    fun enter(column: Int, coefficient: BigFraction) {
        if (coefficient.isZero) return
        coefficients[column] = coefficient
        queue(column)
    }

    fun eliminate(equality: PairedEquality): EliminationOutcome {
        if (!start(equality.key.terms.size, equality.key.bound)) return EliminationOutcome.DECLINED
        for ((column, coefficient) in equality.key.terms) enter(column, coefficient)
        val pivot = clearPivots() ?: return EliminationOutcome.DECLINED
        if (pivot < 0) return if (bound.isZero) EliminationOutcome.REDUNDANT else EliminationOutcome.FALSE
        val commitWork = (coefficients.size.toLong() + 1L) * (sortLogWeight(coefficients.size) + 1L)
        if (stop.stoppedAfter(commitWork)) return EliminationOutcome.DECLINED
        elimination.add(pivot, EliminatedEquality(exactRow(coefficients, bound), equality, steps))
        onStage?.invoke("RECOVERY_EQUALITY_PIVOT")
        return EliminationOutcome.PIVOT
    }

    // The first column without a pivot equality, -1 once the queued columns are cleared, or null on a stop.
    fun clearPivots(): Int? {
        var lastPivot = -1
        while (!heap.isEmpty()) {
            val pivot = heap.popMin()
            if (pivot == lastPivot) continue
            lastPivot = pivot
            val coefficient = coefficients[pivot] ?: continue
            if (pivot !in 0 until elimination.columns) return null
            val equation = elimination.equation(pivot) ?: return pivot
            bound = substitute(pivot, coefficient, equation) ?: return null
        }
        return -1
    }

    private fun substitute(
        pivot: Int,
        pivotCoefficient: BigFraction,
        previous: ExactRationalInequality,
    ): BigFraction? {
        if (stop.stoppedAfter(previous.columns.size + 1L)) return null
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
                queue(column)
                if (stop.stoppedAfter()) return null
            }
        }
        return nextBound
    }

    private fun queue(column: Int) {
        if (!pivotsOnly || elimination.hasPivot(column)) heap.push(column)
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
