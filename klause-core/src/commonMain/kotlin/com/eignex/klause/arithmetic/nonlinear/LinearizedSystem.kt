package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.sqrt

// Sparse Jacobian system at one point. Rows are scaled to unit norm over columns measured in their own magnitude, so
// that a step weighs a change in a coordinate against its size and a residual is a relative one.
//
// A row is written as its entries followed by closeRow. The model decides from rowNorm which rows enter.
@InternalKlauseApi
class LinearizedSystem(
    val point: DoubleArray,
    private val movable: BooleanArray,
    initialEntries: Int,
) {
    private val scale = DoubleArray(point.size) { if (movable[it]) max(1.0, abs(point[it])) else 0.0 }
    private val starts = IntArrayList().apply { add(0) }
    private var slopes = DoubleArray(initialEntries)
    private var columns = IntArray(initialEntries)
    private var entries = 0
    private var gaps = DoubleArray(POLISH_INITIAL_ROWS)
    private var slotOf: IntArray? = null

    var error: Double = 0.0
        private set

    fun entry(column: Int, slope: Double) {
        if (slope == 0.0 || !movable[column]) return
        if (entries == slopes.size) {
            slopes = slopes.copyOf(2 * entries)
            columns = columns.copyOf(slopes.size)
        }
        slopes[entries] = slope * scale[column]
        columns[entries] = column
        entries++
    }

    // Sums the open row's entries on the same column (e.g. x * x = z or an aliased output) in linear time, so that
    // its norm is exact.
    fun mergeRepeatedColumns() {
        val from = starts[starts.size - 1]
        if (entries - from < 2) return
        val slots = slotOf ?: IntArray(scale.size) { -1 }.also { slotOf = it }
        var write = from
        for (read in from until entries) {
            val column = columns[read]
            val slope = slopes[read]
            val previous = slots[column]
            if (previous >= 0) {
                slopes[previous] += slope
            } else {
                slots[column] = write
                columns[write] = column
                slopes[write] = slope
                write++
            }
        }
        for (k in from until write) slots[columns[k]] = -1
        entries = write
    }

    // Norm of the open row's scaled entries; zero when no movable column is in it.
    fun rowNorm(): Double {
        var norm = 0.0
        for (k in starts[starts.size - 1] until entries) norm += slopes[k] * slopes[k]
        return sqrt(norm)
    }

    fun closeRow(gap: Double, norm: Double) {
        for (k in starts[starts.size - 1] until entries) slopes[k] /= norm
        val row = starts.size - 1
        if (row == gaps.size) gaps = gaps.copyOf(2 * gaps.size)
        gaps[row] = gap / norm
        error = max(error, abs(gaps[row]))
        starts.add(entries)
    }

    fun dropRow() {
        entries = starts[starts.size - 1]
    }

    // The smallest change that closes the gaps to first order, or null when the model stops it or it is not finite.
    fun leastChange(model: PolishedModel, maxIterations: Int, frozen: BooleanArray? = null): DoubleArray? {
        val change = leastChangeScaled(gaps.copyOf(starts.size - 1), model, maxIterations, frozen) ?: return null
        for (c in change.indices) {
            change[c] *= scale[c]
            if (!change[c].isFinite()) return null
        }
        return change
    }

    // Negative objective gradient projected onto the tangent nullspace of active constraints `J * d = 0`.
    fun projectedDescentDirection(
        coefficients: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
        model: PolishedModel,
        maxIterations: Int,
    ): DoubleArray? {
        val n = scale.size
        val frozen = BooleanArray(n)
        val negGrad = DoubleArray(n)
        var hasFree = false
        val limit = minOf(n, coefficients.size)
        for (c in 0 until n) {
            if (!movable[c]) {
                frozen[c] = true
                continue
            }
            val g = if (c < limit) coefficients[c] * scale[c] else 0.0
            if ((point[c] <= lower[c] && g > 0.0) || (point[c] >= upper[c] && g < 0.0)) {
                frozen[c] = true
                continue
            }
            if (g != 0.0) {
                negGrad[c] = -g
                hasFree = true
            }
        }
        if (!hasFree) return null
        val rows = starts.size - 1
        val projectedScaled = if (rows == 0) {
            negGrad
        } else {
            val rhs = DoubleArray(rows)
            multiply(negGrad) { row, value -> rhs[row] = value }
            val correction = leastChangeScaled(rhs, model, maxIterations, frozen) ?: return null
            DoubleArray(n) { c -> if (frozen[c]) 0.0 else negGrad[c] - correction[c] }
        }
        var normSq = 0.0
        var directional = 0.0
        for (c in 0 until n) {
            val pc = projectedScaled[c]
            if (!pc.isFinite()) return null
            normSq += pc * pc
            if (c < limit && !frozen[c]) directional += coefficients[c] * scale[c] * pc
        }
        if (normSq <= POLISH_SETTLED * POLISH_SETTLED || directional >= 0.0) return null
        val norm = sqrt(normSq)
        return DoubleArray(n) { c -> (projectedScaled[c] / norm) * scale[c] }
    }

    // Conjugate gradients on the normal equations J * J^T * y = rhs, accumulating x = J^T * y directly without
    // forming J * J^T. Overwrites rhs with the residual.
    private fun leastChangeScaled(
        rhs: DoubleArray,
        model: PolishedModel,
        maxIterations: Int,
        frozen: BooleanArray?,
    ): DoubleArray? {
        val rows = rhs.size
        val change = DoubleArray(scale.size)
        val gradient = DoubleArray(scale.size)
        accumulateTranspose(rhs, frozen, gradient)
        val direction = gradient.copyOf()
        val image = DoubleArray(rows)
        var energy = squared(gradient)
        val settled = energy * POLISH_GRADIENT_DECREASE * POLISH_GRADIENT_DECREASE
        for (iteration in 0 until minOf(rows, maxIterations)) {
            if (energy <= settled) break
            model.chargeIteration(entries)
            if (model.stopped()) return null
            var curvature = 0.0
            multiply(direction) { row, value ->
                image[row] = value
                curvature += value * value
            }
            if (curvature == 0.0) break
            val length = energy / curvature
            for (c in change.indices) change[c] += length * direction[c]
            for (r in rhs.indices) rhs[r] -= length * image[r]
            gradient.fill(0.0)
            accumulateTranspose(rhs, frozen, gradient)
            val nextEnergy = squared(gradient)
            val carried = nextEnergy / energy
            for (c in direction.indices) direction[c] = gradient[c] + carried * direction[c]
            energy = nextEnergy
        }
        for (c in change.indices) if (!change[c].isFinite()) return null
        return change
    }

    private inline fun multiply(vector: DoubleArray, emit: (Int, Double) -> Unit) {
        for (row in 0 until starts.size - 1) {
            var sum = 0.0
            for (k in starts[row] until starts[row + 1]) sum += slopes[k] * vector[columns[k]]
            emit(row, sum)
        }
    }

    private fun accumulateTranspose(vector: DoubleArray, frozen: BooleanArray?, out: DoubleArray) {
        if (frozen == null) addTranspose(vector, out) { true }
        else addTranspose(vector, out) { !frozen[it] }
    }

    private inline fun addTranspose(vector: DoubleArray, out: DoubleArray, include: (Int) -> Boolean) {
        for (row in vector.indices) {
            val value = vector[row]
            for (k in starts[row] until starts[row + 1]) {
                val col = columns[k]
                if (include(col)) out[col] += slopes[k] * value
            }
        }
    }

    private fun squared(values: DoubleArray): Double {
        var sum = 0.0
        for (v in values) sum += v * v
        return sum
    }
}
