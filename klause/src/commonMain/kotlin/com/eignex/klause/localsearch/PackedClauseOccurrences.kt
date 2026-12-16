package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray

// Inline ranges carry their first factor and length. Exceptional rows carry either a
// wide range or an offset into paged 24-bit postings, in the same factor order.
internal class PackedClauseOccurrences(
    private val descriptors: IntArray,
    private val rowStarts: IntArray,
    private val rowSizes: IntArray,
    private val shift: Int,
    private val postings: ClausePostingPages,
) {
    private val lengthMask = Int.MAX_VALUE ushr (Int.SIZE_BITS - 1 - shift)

    fun backingCensus(): String {
        val columns = (descriptors.size.toLong() + rowStarts.size + rowSizes.size) * Int.SIZE_BYTES
        return "packedColumnBytes=$columns " + postings.backingCensus()
    }

    fun toArrays(): Array<IntArray> = Array(descriptors.size) { variable ->
        if (descriptors[variable] == 0) emptyIntArray() else {
            val row = get(variable)
            IntArray(row.size) { row[it] }
        }
    }

    operator fun get(variable: Int): FactorOccurrences {
        val descriptor = descriptors[variable]
        if (descriptor >= 0) return FactorOccurrences(descriptor ushr shift, descriptor and lengthMask)
        val row = descriptor.inv()
        val start = rowStarts[row]
        val size = rowSizes[row]
        return if (start < 0) FactorOccurrences(start.inv(), size)
        else FactorOccurrences(PackedPostingSlice(postings, start, size))
    }

    inline fun forEach(variable: Int, visit: (Int) -> Unit) {
        val descriptor = descriptors[variable]
        if (descriptor >= 0) {
            val start = descriptor ushr shift
            for (id in start until start + (descriptor and lengthMask)) visit(id)
        } else {
            val row = descriptor.inv()
            val start = rowStarts[row]
            val count = rowSizes[row]
            if (start >= 0) {
                postings.forEach(start, count, visit)
            } else {
                val first = start.inv()
                for (id in first until first + count) visit(id)
            }
        }
    }

    fun append(variable: Int, index: Int, factor: Int): Boolean {
        val descriptor = descriptors[variable]
        if (descriptor >= 0) return false
        val start = rowStarts[descriptor.inv()]
        if (start < 0 || (index > 0 && postings[start + index - 1] == factor)) return false
        postings[start + index] = factor
        return true
    }
}

internal class PackedPostingSlice(
    private val postings: ClausePostingPages,
    private val start: Int,
    val size: Int,
) {
    operator fun get(index: Int): Int {
        if (index !in 0 until size) throw IndexOutOfBoundsException()
        return postings[start + index]
    }

    inline fun forEach(visit: (Int) -> Unit) = postings.forEach(start, size, visit)

    fun iterator(): IntIterator = object : IntIterator() {
        private var next = 0

        override fun hasNext(): Boolean = next < size

        override fun nextInt(): Int {
            if (!hasNext()) throw NoSuchElementException()
            return this@PackedPostingSlice[next++]
        }
    }
}

internal class ClausePostingPages(private val pages: Array<ByteArray>) {
    fun backingCensus(): String =
        "postingBytes=${pages.sumOf { it.size.toLong() }} pageArrays=${pages.size}"

    operator fun get(index: Int): Int = read(pages[index ushr SHIFT], (index and MASK) * STRIDE)

    operator fun set(index: Int, id: Int) {
        val page = pages[index ushr SHIFT]
        val offset = (index and MASK) * STRIDE
        page[offset] = id.toByte()
        page[offset + 1] = (id ushr Byte.SIZE_BITS).toByte()
        page[offset + 2] = (id ushr (2 * Byte.SIZE_BITS)).toByte()
    }

    inline fun forEach(start: Int, count: Int, visit: (Int) -> Unit) {
        var next = start
        var remaining = count
        while (remaining > 0) {
            val slot = next and MASK
            val length = minOf(remaining, SIZE - slot)
            val bytes = pages[next ushr SHIFT]
            val end = (slot + length) * STRIDE
            var offset = slot * STRIDE
            while (offset < end) {
                visit(read(bytes, offset))
                offset += STRIDE
            }
            next += length
            remaining -= length
        }
    }

    companion object {
        const val MAX_FACTORS = 1 shl 24
        private const val SHIFT = 18
        private const val SIZE = 1 shl SHIFT
        private const val MASK = SIZE - 1
        private const val STRIDE = 3

        suspend fun SequenceScope<LocalSearchProblem?>.allocatePostingPages(size: Int): ClausePostingPages {
            val count = ((size.toLong() + MASK) ushr SHIFT).toInt()
            val pages = arrayOfNulls<ByteArray>(count)
            yield(null)
            for (i in pages.indices) {
                pages[i] = ByteArray(minOf(SIZE, size - (i shl SHIFT)) * STRIDE)
                yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            return ClausePostingPages(pages as Array<ByteArray>)
        }

        internal fun read(bytes: ByteArray, offset: Int): Int =
            (bytes[offset].toInt() and 0xff) or
                ((bytes[offset + 1].toInt() and 0xff) shl Byte.SIZE_BITS) or
                ((bytes[offset + 2].toInt() and 0xff) shl (2 * Byte.SIZE_BITS))
    }
}
