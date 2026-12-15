package com.eignex.klause.solver

// Built-in selectors often reuse the same descriptors across millions of factors. Custom
// selectors and selections with many distinct descriptors keep direct per-factor storage.
internal class ProjectionTable<out T> private constructor(
    private val values: Array<out T>,
    private val codes: ByteArray?,
    private val compact: Boolean,
) {
    val size: Int get() = codes?.size ?: values.size
    val indices: IntRange get() = 0 until size

    operator fun get(index: Int): T = if (codes == null) values[index] else values[codes[index].descriptorIndex()]

    fun getOrNull(index: Int): T? = if (index in indices) get(index) else null

    fun all(predicate: (T) -> Boolean): Boolean = values.all(predicate)

    inline fun <reified U> reselect(size: Int, select: (Int) -> U): ProjectionTable<U> =
        capture(size, compact, select)

    companion object {
        inline fun <reified T> capture(size: Int, compact: Boolean, select: (Int) -> T): ProjectionTable<T> {
            if (!compact || size < DESCRIPTOR_COUNT) return ProjectionTable(Array(size) { select(it) }, null, compact)
            val codes = ByteArray(size)
            val descriptors = ArrayList<T>()
            val indices = HashMap<T, Int>()
            for (index in codes.indices) {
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
                    return ProjectionTable(dense, null, compact)
                }
                val code = descriptors.size
                indices[value] = code
                descriptors.add(value)
                codes[index] = code.toByte()
            }
            return ProjectionTable(descriptors.toTypedArray(), codes, compact)
        }
    }
}

private const val DESCRIPTOR_COUNT = 256

private fun Byte.descriptorIndex(): Int = toInt() and 0xff
