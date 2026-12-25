package com.eignex.klause.projection

// Built-in selectors often reuse the same descriptors across millions of factors. Custom
// selectors and selections with many distinct descriptors keep direct per-factor storage. Large
// uniform selections retain one descriptor, and compact indexed selections use one byte per factor.
internal class ProjectionTable<out T> private constructor(
    private val values: Array<out T>,
    private val codes: ByteArray?,
    private val compact: Boolean,
    val size: Int,
) {
    val indices: IntRange get() = 0 until size
    val isUniform: Boolean get() = values.size == 1

    operator fun get(index: Int): T = when {
        codes != null -> values[codes[index].descriptorIndex()]
        values.size == size -> values[index]
        index >= 0 && index < size -> values[0]
        else -> throw IndexOutOfBoundsException("factor index $index outside size $size")
    }

    fun getOrNull(index: Int): T? = if (index >= 0 && index < size) get(index) else null

    fun all(predicate: (T) -> Boolean): Boolean = values.all(predicate)

    inline fun <reified U> reselect(size: Int, select: (Int) -> U): ProjectionTable<U> =
        capture(size, compact, select)

    companion object {
        inline fun <reified T> uniform(size: Int, compact: Boolean, value: T): ProjectionTable<T> =
            ProjectionTable(arrayOf(value), null, compact, size)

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

        private inline fun <reified T> captureDiverse(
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
                    return ProjectionTable(dense, null, compact = true, size = size)
                }
                val code = descriptors.size
                indices[value] = code
                descriptors.add(value)
                codes[index] = code.toByte()
            }
            return ProjectionTable(descriptors.toTypedArray(), codes, compact = true, size = size)
        }
    }
}

private const val DESCRIPTOR_COUNT = 256

private fun Byte.descriptorIndex(): Int = toInt() and 0xff
