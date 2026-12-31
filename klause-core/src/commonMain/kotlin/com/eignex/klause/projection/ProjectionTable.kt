package com.eignex.klause.projection

import com.eignex.klause.InternalKlauseApi

// Built-in selectors often reuse the same descriptors across millions of factors. Custom
// selectors and selections with many distinct descriptors keep direct per-factor storage. Large
// uniform selections retain one descriptor, uniform prefixes with a short appended tail retain only
// the prefix descriptor plus tail entries, and compact indexed selections use one byte per factor.
@InternalKlauseApi
class ProjectionTable<out T> @InternalKlauseApi constructor(
    private val values: Array<out T>,
    private val codes: ByteArray?,
    @InternalKlauseApi
    val isCompact: Boolean,
    val size: Int,
    private val uniformPrefix: Int = 0,
) {
    val indices: IntRange get() = 0 until size
    val isUniform: Boolean get() = size > 0 && values.size == 1
    val uniformSpan: Int get() = if (isUniform) size else uniformPrefix

    operator fun get(index: Int): T = when {
        index < 0 || index >= size -> throw IndexOutOfBoundsException("factor index $index outside size $size")
        codes != null -> values[codes[index].descriptorIndex()]
        values.size == size -> values[index]
        uniformPrefix > 0 -> if (index < uniformPrefix) values[0] else values[1 + (index - uniformPrefix)]
        else -> values[0]
    }

    fun getOrNull(index: Int): T? = if (index >= 0 && index < size) get(index) else null

    fun all(predicate: (T) -> Boolean): Boolean = values.all(predicate)

    inline fun <reified U> reselect(size: Int, select: (Int) -> U): ProjectionTable<U> =
        capture(size, isCompact, select)

    @InternalKlauseApi
    companion object {
        inline fun <reified T> uniform(size: Int, compact: Boolean, value: T): ProjectionTable<T> =
            if (size == 0) {
                ProjectionTable(emptyArray(), null, compact, 0)
            } else {
                ProjectionTable(arrayOf(value), null, compact, size)
            }

        inline fun <reified T> prefixed(
            size: Int,
            compact: Boolean,
            prefix: Int,
            prefixValue: T,
            selectSuffix: (Int) -> T,
        ): ProjectionTable<T> {
            val suffixCount = size - prefix
            if (!compact || prefix <= 0 || suffixCount !in 1 until DESCRIPTOR_COUNT) {
                return capture(size, compact) { if (it < prefix) prefixValue else selectSuffix(it) }
            }
            var allSame = true
            val entries = Array(1 + suffixCount) { slot ->
                if (slot == 0) {
                    prefixValue
                } else {
                    selectSuffix(prefix + slot - 1).also { if (it != prefixValue) allSame = false }
                }
            }
            return if (allSame) {
                uniform(size, compact, prefixValue)
            } else {
                ProjectionTable(entries, null, compact, size, uniformPrefix = prefix)
            }
        }

        inline fun <reified T> capture(size: Int, compact: Boolean, select: (Int) -> T): ProjectionTable<T> {
            if (!compact || size < DESCRIPTOR_COUNT) {
                return ProjectionTable(Array(size) { select(it) }, null, compact, size)
            }
            val first = select(0)
            for (index in 1 until size) {
                val value = select(index)
                if (value != first) return captureDiverse(size, first, index, value, select)
            }
            return uniform(size, compact, first)
        }

        inline fun <reified T> captureDiverse(
            size: Int,
            first: T,
            differingIndex: Int,
            differingValue: T,
            select: (Int) -> T,
        ): ProjectionTable<T> {
            val codes = ByteArray(size)
            val descriptors = arrayListOf(first, differingValue)
            val indices = hashMapOf(first to 0, differingValue to 1)
            codes[differingIndex] = 1
            for (index in differingIndex + 1 until size) {
                val value = select(index)
                val existing = indices[value]
                if (existing != null) {
                    codes[index] = existing.toByte()
                    continue
                }
                if (descriptors.size == DESCRIPTOR_COUNT) {
                    val dense = Array(size) { position ->
                        when {
                            position < index -> descriptors[codes[position].descriptorIndex()]
                            position == index -> value
                            else -> select(position)
                        }
                    }
                    return ProjectionTable(dense, null, isCompact = true, size = size)
                }
                val code = descriptors.size
                indices[value] = code
                descriptors.add(value)
                codes[index] = code.toByte()
            }
            return ProjectionTable(descriptors.toTypedArray(), codes, isCompact = true, size = size)
        }
    }
}

@InternalKlauseApi
inline fun <reified T> ProjectionTable<T>.keepingPrefix(
    kept: Int,
    newSize: Int,
    selectTail: (Int) -> T,
): ProjectionTable<T> {
    val span = uniformSpan.coerceAtMost(kept)
    return when {
        isCompact && span > 0 && span == newSize -> ProjectionTable.uniform(newSize, compact = true, get(0))
        isCompact && span > 0 && newSize - span in 1 until DESCRIPTOR_COUNT ->
            ProjectionTable.prefixed(newSize, compact = true, span, get(0)) { index ->
                if (index < kept) get(index) else selectTail(index)
            }
        else -> reselect(newSize) { index -> if (index < kept) get(index) else selectTail(index) }
    }
}

@InternalKlauseApi
inline fun <reified T, reified U> ProjectionTable<T>.projectUniformOrReselect(
    newSize: Int,
    transformUniform: (T) -> U,
    select: (Int) -> U,
): ProjectionTable<U> = when {
    newSize == 0 -> ProjectionTable.capture(0, isCompact, select)
    isUniform -> ProjectionTable.uniform(newSize, isCompact, transformUniform(get(0)))
    else -> reselect(newSize, select)
}

@InternalKlauseApi
const val DESCRIPTOR_COUNT = 256

@PublishedApi
@InternalKlauseApi
internal fun Byte.descriptorIndex(): Int = toInt() and 0xff
