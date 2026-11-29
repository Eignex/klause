package com.eignex.klause.arithmetic.polynomial

import com.eignex.util.collections.MutableIntObjectMap

// The polynomial's logical length need not fit a dense allocation. Ownership of entries is transferred.
internal class SparseCoefficients<T : Any>(
    override val size: Int,
    private val zero: T,
    private val entries: MutableIntObjectMap<T>,
) : AbstractList<T>(), RandomAccess {
    private val degrees = IntArray(entries.size).also { keys ->
        var index = 0
        entries.forEach { degree, _ -> keys[index++] = degree }
        keys.sort()
    }
    val storedCount: Int get() = degrees.size
    val storedDegree: Int get() = degrees.lastOrNull() ?: -1

    override fun get(index: Int): T {
        if (index !in indices) throw IndexOutOfBoundsException("coefficient $index outside size $size")
        return entries[index] ?: zero
    }

    fun degreeAt(position: Int): Int = degrees[position]

    fun trimTo(size: Int): SparseCoefficients<T> {
        if (size == this.size) return this
        val retained = MutableIntObjectMap<T>()
        for (degree in degrees) {
            if (degree >= size) break
            retained.put(degree, checkNotNull(entries[degree]))
        }
        return SparseCoefficients(size, zero, retained)
    }
}

internal inline fun <T : Any> List<T>.forEachStored(action: (Int, T) -> Unit) {
    if (this is SparseCoefficients<*>) {
        for (position in 0 until storedCount) {
            val degree = degreeAt(position)
            action(degree, this[degree])
        }
    } else {
        for (degree in indices) action(degree, this[degree])
    }
}

internal inline fun <T : Any, R : Any> List<T>.mapStored(
    zero: R,
    isZero: (R) -> Boolean,
    transform: (T) -> R,
): List<R> {
    if (this !is SparseCoefficients<*>) return map(transform)
    val mapped = MutableIntObjectMap<R>()
    forEachStored { degree, value ->
        val result = transform(value)
        if (!isZero(result)) mapped.put(degree, result)
    }
    return SparseCoefficients(size, zero, mapped)
}
