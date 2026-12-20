package com.eignex.util.linalg

/**
 * Mutable column-major matrix, including borrowed rectangles of another matrix or buffer.
 * Entry `A(row, col)` is at `offset + row + col * leadingDimension` in [values]. Factories allocate
 * or borrow storage; [view] shares it. Equality and hashing compare logical entries, including
 * signed zeros and NaNs. Do not use the matrix as a hash-map key while mutating its entries.
 *
 * @property rows number of rows.
 * @property cols number of columns.
 * @property values shared backing buffer, which may include entries outside this matrix.
 * @property offset buffer index of `A(0, 0)`, or an in-bounds boundary for an empty matrix.
 * @property leadingDimension distance between consecutive column starts, at least [rows].
 */
class DenseMatrix internal constructor(
    override val rows: Int,
    override val cols: Int,
    val values: DoubleArray,
    val offset: Int = 0,
    val leadingDimension: Int = rows,
) : Matrix {
    internal constructor(rows: Int, cols: Int = rows) : this(rows, cols, DoubleArray(entryCount(rows, cols)))

    init {
        requireNonNegativeShape(rows, cols)
        require(offset >= 0 && offset <= values.size) { "matrix offset outside buffer" }
        require(leadingDimension >= rows) { "leading dimension must be at least the row count" }
        if (rows > 0 && cols > 0) {
            val end = offset.toLong() + (cols - 1).toLong() * leadingDimension + rows
            require(end <= values.size) { "matrix rectangle exceeds buffer" }
        }
    }

    override fun get(row: Int, col: Int): Double {
        requireInBounds(row, col, rows, cols)
        return values[offset + row + col * leadingDimension]
    }

    /** Writes [value] at ([row], [col]). */
    operator fun set(row: Int, col: Int, value: Double) {
        requireInBounds(row, col, rows, cols)
        values[offset + row + col * leadingDimension] = value
    }

    override fun toArray(): Array<DoubleArray> = Array(rows) { i ->
        DoubleArray(cols) { j -> values[offset + i + j * leadingDimension] }
    }

    /**
     * Borrows a rectangle without copying. Mutations through either reference are shared.
     * Offsets and extents are relative to this matrix; nested views retain its leading dimension.
     */
    fun view(
        rowOffset: Int = 0,
        columnOffset: Int = 0,
        rows: Int = this.rows - rowOffset,
        cols: Int = this.cols - columnOffset,
    ): DenseMatrix {
        require(rowOffset in 0..this.rows && columnOffset in 0..this.cols) { "view origin outside matrix" }
        require(rows >= 0 && rows <= this.rows - rowOffset && cols >= 0 && cols <= this.cols - columnOffset) {
            "view rectangle outside matrix"
        }
        val origin = if (rows == 0 || cols == 0) offset else offset + rowOffset + columnOffset * leadingDimension
        return DenseMatrix(rows, cols, values, origin, leadingDimension)
    }

    /** Returns a writable view of [column] sharing this matrix's backing buffer. */
    fun columnView(column: Int): DenseVector {
        requireInBounds(column, cols)
        val origin = if (rows == 0) offset else offset + column * leadingDimension
        return DenseVector.wrap(values, origin, rows)
    }

    /** Visits writable column views in column order, including empty columns. */
    inline fun forEachColumns(action: (column: DenseVector) -> Unit) {
        for (j in 0 until cols) action(columnView(j))
    }

    /** Returns an owning compact copy of this matrix's logical rectangle. */
    fun copy(): DenseMatrix {
        val out = DoubleArray(entryCount(rows, cols))
        if (rows > 0 && cols > 0) {
            if (leadingDimension == rows) {
                values.copyInto(out, 0, offset, offset + rows * cols)
            } else {
                for (j in 0 until cols) {
                    val src = offset + j * leadingDimension
                    values.copyInto(out, j * rows, src, src + rows)
                }
            }
        }
        return DenseMatrix(rows, cols, out)
    }

    /** Copies all entries from equally shaped [source] into this matrix, staging aliased buffers safely. */
    fun copyFrom(source: Matrix) {
        require(source.rows == rows && source.cols == cols) {
            "matrix shape mismatch: expected ${rows}x$cols, got ${source.rows}x${source.cols}"
        }
        if (rows == 0 || cols == 0) return
        when (source) {
            is DenseMatrix -> {
                if (source.values === values) {
                    val snapshot = source.copy()
                    copyDense(snapshot)
                } else {
                    copyDense(source)
                }
            }

            is SparseMatrix -> {
                val coefficients = if (source.values === values) values.copyOf(source.nnz) else source.values
                for (j in 0 until cols) {
                    val base = offset + j * leadingDimension
                    values.fill(0.0, base, base + rows)
                    for (k in source.colPointers[j] until source.colPointers[j + 1]) {
                        values[base + source.rowIndices[k]] = coefficients[k]
                    }
                }
            }

            else -> {
                val snapshot = DoubleArray(entryCount(rows, cols))
                for (j in 0 until cols) {
                    for (i in 0 until rows) snapshot[i + j * rows] = source[i, j]
                }
                for (j in 0 until cols) {
                    snapshot.copyInto(values, offset + j * leadingDimension, j * rows, (j + 1) * rows)
                }
            }
        }
    }

    private fun copyDense(source: DenseMatrix) {
        if (leadingDimension == rows && source.leadingDimension == rows) {
            source.values.copyInto(values, offset, source.offset, source.offset + rows * cols)
        } else {
            for (j in 0 until cols) {
                val src = source.offset + j * source.leadingDimension
                source.values.copyInto(values, offset + j * leadingDimension, src, src + rows)
            }
        }
    }

    /** Returns an owning compact transpose of this matrix's logical entries. */
    fun transpose(): DenseMatrix {
        val out = DoubleArray(entryCount(cols, rows))
        for (j in 0 until cols) {
            val base = offset + j * leadingDimension
            for (i in 0 until rows) out[j + i * cols] = values[base + i]
        }
        return DenseMatrix(cols, rows, out)
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is DenseMatrix || rows != other.rows || cols != other.cols) return false
        for (j in 0 until cols) {
            for (i in 0 until rows) {
                if (values[offset + i + j * leadingDimension].toBits() !=
                    other.values[other.offset + i + j * other.leadingDimension].toBits()
                ) {
                    return false
                }
            }
        }
        return true
    }

    override fun hashCode(): Int {
        var entriesHash = 1
        for (j in 0 until cols) {
            for (i in 0 until rows) {
                entriesHash = 31 * entriesHash + values[offset + i + j * leadingDimension].hashCode()
            }
        }
        return (rows * 31 + cols) * 31 + entriesHash
    }

    override fun toString(): String = "DenseMatrix(${rows}x$cols)"

    /** Factories for dense matrices. */
    companion object {
        /** Copies an `Array<DoubleArray>` of rows into a fresh column-major dense matrix. */
        fun ofRows(rows: Array<DoubleArray>): DenseMatrix {
            val r = rows.size
            val c = if (r == 0) 0 else rows[0].size
            require(rows.all { it.size == c }) { "all rows must have the same length" }
            val flat = DoubleArray(entryCount(r, c))
            for (i in 0 until r) {
                val row = rows[i]
                for (j in 0 until c) flat[i + j * r] = row[j]
            }
            return DenseMatrix(r, c, flat)
        }

        /** Creates a zero-filled matrix of shape [rows] x [cols], square when [cols] is omitted. */
        fun zero(rows: Int, cols: Int = rows): DenseMatrix = DenseMatrix(rows, cols)

        /** Creates a square diagonal matrix of [size] scaled by [diagonal]. */
        fun diagonal(size: Int, diagonal: Double = 1.0): DenseMatrix {
            val m = DenseMatrix(size, size)
            for (i in 0 until size) m[i, i] = diagonal
            return m
        }

        /** Borrows [values] without copying, using column-major layout with optional offset and padding. */
        fun wrap(
            rows: Int,
            cols: Int,
            values: DoubleArray,
            offset: Int = 0,
            leadingDimension: Int = rows,
        ): DenseMatrix = DenseMatrix(rows, cols, values, offset, leadingDimension)

        internal fun entryCount(rows: Int, cols: Int): Int {
            requireNonNegativeShape(rows, cols)
            val count = rows.toLong() * cols
            require(count <= Int.MAX_VALUE) {
                "shape ${rows}x$cols needs $count entries, more than one array can hold"
            }
            return count.toInt()
        }
    }
}
