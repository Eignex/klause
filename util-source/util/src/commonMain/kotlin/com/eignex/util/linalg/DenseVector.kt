package com.eignex.util.linalg

/**
 * Mutable dense vector, including borrowed slices with positive or negative strides.
 * Entry `x(i)` is at `offset + i * stride` in [values]. Factories allocate or borrow storage; [view]
 * shares it. Equality and hashing compare logical entries, including signed zeros and NaNs.
 * Do not use the vector as a hash-map key while mutating its entries.
 *
 * @property values the shared backing buffer, which may include entries outside this vector.
 * @property offset the first logical entry's buffer index, or an in-bounds boundary for an empty vector.
 * @property size the number of logical entries.
 * @property stride the nonzero physical distance between consecutive entries; negative strides are supported.
 */
class DenseVector internal constructor(
    val values: DoubleArray,
    val offset: Int,
    override val size: Int,
    val stride: Int,
) : Vector {
    init {
        requireViewBounds(values.size, offset, size, stride, "vector view")
    }

    override fun get(index: Int): Double {
        requireInBounds(index, size)
        return values[offset + index * stride]
    }

    override fun set(index: Int, value: Double) {
        requireInBounds(index, size)
        values[offset + index * stride] = value
    }

    override fun toDoubleArray(): DoubleArray = if (stride == 1) {
        values.copyOfRange(offset, offset + size)
    } else {
        DoubleArray(size) { values[offset + it * stride] }
    }

    /** Returns an owning, contiguous copy of the logical entries. */
    fun copy(): DenseVector = wrap(toDoubleArray())

    /**
     * Borrows a slice addressed in this vector's logical indices. The offset and stride compose with the
     * existing layout, and both endpoints must remain within this vector. An empty slice may start at [size].
     */
    fun view(offset: Int, size: Int, stride: Int = 1): DenseVector {
        requireViewBounds(this.size, offset, size, stride, "logical vector view")
        val physicalStride = this.stride.toLong() * stride
        require(physicalStride in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
            "composed stride $physicalStride exceeds Int capacity"
        }
        val physicalOffset = this.offset.toLong() + offset.toLong() * this.stride
        val origin = if (size == 0) physicalOffset.coerceIn(0L, values.size.toLong()) else physicalOffset
        return DenseVector(values, origin.toInt(), size, physicalStride.toInt())
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is DenseVector || size != other.size) return false
        for (i in 0 until size) {
            if (values[offset + i * stride].toBits() != other.values[other.offset + i * other.stride].toBits()) {
                return false
            }
        }
        return true
    }

    override fun hashCode(): Int {
        var hash = 1
        for (i in 0 until size) hash = 31 * hash + values[offset + i * stride].hashCode()
        return hash
    }

    override fun toString(): String = "DenseVector(size=$size, offset=$offset, stride=$stride)"

    /** Factories for allocated or borrowed dense vector storage. */
    companion object {
        /** Copies [values] into independent contiguous storage. */
        fun of(values: DoubleArray): DenseVector = DenseVector(values.copyOf(), 0, values.size, 1)

        /** Allocates a zero-filled contiguous vector of [size] entries. */
        fun zero(size: Int): DenseVector {
            require(size >= 0) { "negative size: $size" }
            return DenseVector(DoubleArray(size), 0, size, 1)
        }

        /**
         * Borrows [size] entries of [values], starting at [offset] with the given [stride]. No entries
         * are copied; mutations through either reference are shared.
         */
        fun wrap(
            values: DoubleArray,
            offset: Int = 0,
            size: Int = values.size - offset,
            stride: Int = 1,
        ): DenseVector = DenseVector(values, offset, size, stride)
    }
}
