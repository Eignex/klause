package com.eignex.klause.simplex.basis

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.linalg.SparseMatrix
import com.eignex.util.linalg.SparseSlices
import com.eignex.util.linalg.euclideanNorm

// From this share of stored positions, one contiguous pass over the whole array costs less than the indexed
// loads, and reaches the vectorised kernel. Positions outside the support hold zero, so the norm is the same.
private const val DENSE_NORM_DENSITY = 0.25

// Dense values with unique sparse support. Explicit zeros stay stored until clear; arrays never escape.
// Setting [retainForUpdate] lets the basis solver cache its pre-U FTRAN intermediate for this carrier so a
// subsequent `update` receiving the same unmodified carrier avoids re-multiplying `U * spike`.
@InternalKlauseApi
class IndexedVector(val size: Int, @InternalKlauseApi val retainForUpdate: Boolean = false) {
    init {
        require(size >= 0)
    }

    @PublishedApi
    internal val values = DoubleArray(size)

    @PublishedApi
    internal val indices = IntArray(size)
    private val stored = IntArray(size)
    var count: Int = 0
        private set

    var version: Long = 0L
        private set
    val density: Double get() = if (size == 0) 0.0 else count.toDouble() / size

    operator fun get(i: Int): Double = values[i]

    fun dot(matrix: SparseMatrix, column: Int): Double = matrix.dotColumn(column, values)

    fun dotWithMagnitude(
        matrix: SparseMatrix,
        column: Int,
        slot: Int,
        product: DoubleArray,
        magnitude: DoubleArray,
    ) {
        matrix.dotColumnWithMagnitude(column, values) { dot, mag ->
            product[slot] = dot
            magnitude[slot] = mag
        }
    }

    fun nrm2(): Double {
        if (count >= DENSE_NORM_DENSITY * size) return SparseSlices.nrm2(values)
        return euclideanNorm(count) { values[indices[it]] }
    }

    inline fun forEachStored(block: (Int, Double) -> Unit) {
        for (k in 0 until count) {
            val i = indices[k]
            block(i, values[i])
        }
    }

    fun store(i: Int, value: Double) {
        require(i in 0 until size)
        require(stored[i] == 0) { "position $i is already stored" }
        stored[i] = 1
        indices[count++] = i
        values[i] = value
        version++
    }

    fun clear() {
        SparseSlices.clearTouchedUnchecked(indices, 0, count, values, stored)
        count = 0
        version++
    }

    fun unit(i: Int) {
        require(i in 0 until size)
        clear()
        store(i, 1.0)
    }

    fun scatterColumn(matrix: SparseMatrix, column: Int) {
        require(matrix.rows == size && column in 0 until matrix.cols)
        clear()
        matrix.forEachInColumn(column) { i, value -> if (value != 0.0) store(i, value) }
    }

    // The input is canonical sparse support: indices are unique and values are nonzero.
    fun scatterStored(indices: IntArray, indexOffset: Int, source: DoubleArray, valueOffset: Int, count: Int) {
        clear()
        this.count = SparseSlices.scatterAxpyUnchecked(
            1.0, indices, indexOffset, source, valueOffset, count,
            values, stored, 1, this.indices, 0, 0,
        )
        version++
    }

    // Accumulates alpha * source into stored positions; indices within the slice must be unique.
    @Suppress("LongParameterList")
    fun addScaledStored(
        alpha: Double,
        indices: IntArray,
        indexOffset: Int,
        source: DoubleArray,
        valueOffset: Int,
        count: Int,
    ) {
        if (alpha == 0.0 || count == 0) return
        this.count = SparseSlices.scatterAxpyUnchecked(
            alpha, indices, indexOffset, source, valueOffset, count,
            values, stored, 1, this.indices, 0, this.count,
        )
        version++
    }

    fun scatter(dense: DoubleArray) {
        require(dense.size == size)
        clear()
        for (i in dense.indices) if (dense[i] != 0.0) store(i, dense[i])
    }

    fun copyFrom(source: IndexedVector) {
        require(source.size == size)
        if (source === this) return
        clear()
        source.forEachStored { i, value -> if (value != 0.0) store(i, value) }
    }

    fun gather(out: DoubleArray): DoubleArray {
        require(out.size == size)
        values.copyInto(out)
        return out
    }

    fun toDoubleArray(): DoubleArray = gather(DoubleArray(size))
}
