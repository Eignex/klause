package com.eignex.util.linalg

/** Mutable vector contract with a fixed logical size. */
interface Vector {
    /** Number of entries, counting unstored zeros of a sparse vector. */
    val size: Int

    /** Entry at [index]. Throws [IndexOutOfBoundsException] outside `0 until size`. */
    operator fun get(index: Int): Double

    /** Writes [value] at [index]. Throws [IndexOutOfBoundsException] outside `0 until size`. */
    operator fun set(index: Int, value: Double)

    /** Materialises into a fresh dense [DoubleArray], independent of the internal storage. */
    fun toDoubleArray(): DoubleArray = DoubleArray(size) { get(it) }
}

/**
 * Visits each stored entry as `(index, value)` in ascending index order. A [SparseVector] visits
 * only its stored positions (including stored zeros); other vectors visit every index.
 */
inline fun Vector.forEachStored(action: (index: Int, value: Double) -> Unit) {
    when (this) {
        is DenseVector -> {
            val data = values
            var p = offset
            for (i in 0 until size) {
                action(i, data[p])
                p += stride
            }
        }

        is SparseVector -> {
            val idx = indices
            val vals = values
            for (k in 0 until nnz) action(idx[k], vals[k])
        }

        else -> for (i in 0 until size) action(i, this[i])
    }
}

/**
 * Returns an independent copy of the logical entries. Sparse vectors keep their stored pattern
 * (including stored zeros); dense views and custom vectors produce owning dense storage.
 */
fun Vector.copy(): Vector = when (this) {
    is DenseVector -> copy()
    is SparseVector -> copy()
    else -> DenseVector.wrap(toDoubleArray())
}
