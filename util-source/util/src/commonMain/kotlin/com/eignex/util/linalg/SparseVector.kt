package com.eignex.util.linalg

import com.eignex.util.arrays.lowerBoundInt

/**
 * Sparse vector with strictly ascending stored indices in `0 until size`.
 *
 * [indices] and [values] are live backing arrays for zero-copy traversal; do not mutate [indices].
 * Inserting an absent entry through [set] replaces both backing arrays; re-read them after
 * structural writes. Stored zeros are preserved.
 *
 * @property size logical length, counting unstored zeros.
 */
class SparseVector internal constructor(
    override val size: Int,
    private var storedIndices: IntArray,
    private var storedValues: DoubleArray,
) : Vector {
    /** Live stored positions in strictly ascending order. Do not mutate this buffer. */
    val indices: IntArray get() = storedIndices

    /** Live stored values parallel to [indices]. */
    val values: DoubleArray get() = storedValues

    /** Number of stored entries. */
    val nnz: Int get() = storedValues.size

    init {
        require(size >= 0) { "negative size: $size" }
        require(storedIndices.size == storedValues.size) {
            "indices/values length mismatch: ${storedIndices.size} vs ${storedValues.size}"
        }
        for (k in storedIndices.indices) {
            require(storedIndices[k] in 0 until size) {
                "indices[$k]=${storedIndices[k]} outside [0,$size)"
            }
            require(k == 0 || storedIndices[k - 1] < storedIndices[k]) {
                "indices must be strictly ascending; found ${storedIndices[k - 1]} then ${storedIndices[k]} at $k"
            }
        }
    }

    /** Stored value at [index], or `0.0` when absent. */
    override fun get(index: Int): Double {
        requireInBounds(index, size)
        val position = storedIndices.lowerBoundInt(index, 0, storedIndices.size)
        return if (position < storedIndices.size && storedIndices[position] == index) storedValues[position] else 0.0
    }

    /** Writes [value] at [index], inserting the position if absent. Explicitly written zeros remain stored. */
    override fun set(index: Int, value: Double) {
        requireInBounds(index, size)
        val count = storedIndices.size
        val position = storedIndices.lowerBoundInt(index, 0, count)
        if (position < count && storedIndices[position] == index) {
            storedValues[position] = value
            return
        }
        val nextIndices = IntArray(count + 1)
        val nextValues = DoubleArray(count + 1)
        storedIndices.copyInto(nextIndices, 0, 0, position)
        storedValues.copyInto(nextValues, 0, 0, position)
        nextIndices[position] = index
        nextValues[position] = value
        storedIndices.copyInto(nextIndices, position + 1, position, count)
        storedValues.copyInto(nextValues, position + 1, position, count)
        storedIndices = nextIndices
        storedValues = nextValues
    }

    override fun toDoubleArray(): DoubleArray {
        val out = DoubleArray(size)
        for (k in storedIndices.indices) out[storedIndices[k]] = storedValues[k]
        return out
    }

    /** Returns an independent copy with the same stored pattern, including stored zeros. */
    fun copy(): SparseVector = SparseVector(size, storedIndices.copyOf(), storedValues.copyOf())

    /** Returns a copy of the stored indices in strictly ascending order. */
    fun copyIndices(): IntArray = storedIndices.copyOf()

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is SparseVector || size != other.size || nnz != other.nnz) return false
        for (k in 0 until nnz) {
            if (storedIndices[k] != other.storedIndices[k] ||
                storedValues[k].toBits() != other.storedValues[k].toBits()
            ) {
                return false
            }
        }
        return true
    }

    override fun hashCode(): Int {
        var indexHash = 1
        var valueHash = 1
        for (k in 0 until nnz) {
            indexHash = 31 * indexHash + storedIndices[k]
            valueHash = 31 * valueHash + storedValues[k].hashCode()
        }
        return (size * 31 + indexHash) * 31 + valueHash
    }

    override fun toString(): String = "SparseVector(size=$size, nnz=$nnz)"

    /** Factories for sparse vectors. */
    companion object {
        /** Builds a sparse vector by sorting [indices] and summing duplicate entries in input order. */
        fun of(size: Int, indices: IntArray, values: DoubleArray): SparseVector {
            require(size >= 0) { "negative size: $size" }
            require(indices.size == values.size) {
                "indices/values length mismatch: ${indices.size} vs ${values.size}"
            }
            for (k in indices.indices) {
                require(indices[k] in 0 until size) { "indices[$k]=${indices[k]} outside [0,$size)" }
            }
            val order = LongArray(indices.size) { (indices[it].toLong() shl Int.SIZE_BITS) or it.toLong() }
            order.sort()
            val outIndices = IntArray(indices.size)
            val outValues = DoubleArray(values.size)
            var count = 0
            for (encoded in order) {
                val k = encoded.toInt()
                if (count > 0 && outIndices[count - 1] == indices[k]) {
                    outValues[count - 1] += values[k]
                } else {
                    outIndices[count] = indices[k]
                    outValues[count] = values[k]
                    count++
                }
            }
            return SparseVector(
                size,
                if (count == outIndices.size) outIndices else outIndices.copyOf(count),
                if (count == outValues.size) outValues else outValues.copyOf(count),
            )
        }

        /** Wraps arrays already in strictly ascending index order without copying. */
        fun wrap(size: Int, indices: IntArray, values: DoubleArray): SparseVector =
            SparseVector(size, indices, values)
    }
}
