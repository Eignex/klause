package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray
import kotlin.math.abs

// Exceptional rows encode a wide range or a byte offset. Short scattered rows can
// store gaps while bounding how many IDs random access reads.
internal class PackedClauseOccurrences(
    private val descriptors: IntArray,
    private val rowStarts: IntArray,
    private val rowSizes: IntArray,
    private val shift: Int,
    private val postings: ClausePostingPages,
) {
    private val lengthMask = Int.MAX_VALUE ushr (Int.SIZE_BITS - 1 - shift)

    fun toArrays(): Array<IntArray> = Array(descriptors.size) { variable ->
        if (descriptors[variable] == 0) emptyIntArray() else {
            val row = get(variable)
            val ids = IntArray(row.size)
            var cursor = 0
            row.forEach { ids[cursor++] = it }
            ids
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

    fun append(variable: Int, factor: Int, previous: IntArray) {
        val descriptor = descriptors[variable]
        if (descriptor >= 0) return
        val row = descriptor.inv()
        val offset = rowStarts[row]
        val stamp = factor + 1
        val last = previous[row]
        if (offset < 0 || last == stamp) return
        rowStarts[row] = if (rowSizes[row] < 0) {
            postings.writeGap(offset, factor - maxOf(0, last - 1))
        } else {
            postings.writeAbsolute(offset, factor)
            offset + ClausePostingPages.ABSOLUTE_BYTES
        }
        previous[row] = stamp
    }

    suspend fun SequenceScope<LocalSearchProblem?>.finishPostingRows() {
        // Fill cursors are contiguous row ends. Recover their starts without retaining both.
        var start = 0
        for (from in rowStarts.indices step PROJECTION_BATCH) {
            for (i in from until from + minOf(PROJECTION_BATCH, rowStarts.size - from)) {
                val end = rowStarts[i]
                if (end < 0) continue
                rowStarts[i] = start
                start = end
            }
            yield(null)
        }
    }
}

internal class PackedPostingSlice(
    private val postings: ClausePostingPages,
    private val start: Int,
    private val signedSize: Int,
) {
    val size: Int get() = abs(signedSize)

    operator fun get(index: Int): Int {
        if (index !in 0 until size) throw IndexOutOfBoundsException("Posting index $index outside 0 until $size")
        if (signedSize > 0) return postings.readAbsolute(start + index * ClausePostingPages.ABSOLUTE_BYTES)
        var offset = start
        var factor = 0
        repeat(index + 1) {
            val entry = postings.readGap(offset)
            offset = (entry ushr Int.SIZE_BITS).toInt()
            factor += entry.toInt()
        }
        return factor
    }

    inline fun forEach(visit: (Int) -> Unit) = postings.forEach(start, signedSize, visit)

    fun iterator(): IntIterator = object : IntIterator() {
        private var remaining = size
        private var offset = start
        private var factor = 0

        override fun hasNext(): Boolean = remaining > 0

        override fun nextInt(): Int {
            if (!hasNext()) throw NoSuchElementException()
            remaining--
            if (signedSize > 0) {
                val id = postings.readAbsolute(offset)
                offset += ClausePostingPages.ABSOLUTE_BYTES
                return id
            }
            val entry = postings.readGap(offset)
            offset = (entry ushr Int.SIZE_BITS).toInt()
            factor += entry.toInt()
            return factor
        }
    }
}

internal class ClausePostingPages(private val pages: Array<ByteArray>) {
    private fun readByte(index: Int): Int = pages[index ushr SHIFT][index and MASK].toInt() and 0xff

    private fun writeByte(index: Int, value: Int) {
        pages[index ushr SHIFT][index and MASK] = value.toByte()
    }

    fun readAbsolute(index: Int): Int {
        val offset = index and MASK
        return if (offset <= SIZE - ABSOLUTE_BYTES) {
            val page = pages[index ushr SHIFT]
            (page[offset].toInt() and 0xff) or
                ((page[offset + 1].toInt() and 0xff) shl Byte.SIZE_BITS) or
                ((page[offset + 2].toInt() and 0xff) shl (2 * Byte.SIZE_BITS))
        } else {
            readByte(index) or (readByte(index + 1) shl Byte.SIZE_BITS) or
                (readByte(index + 2) shl (2 * Byte.SIZE_BITS))
        }
    }

    fun writeAbsolute(index: Int, id: Int) {
        writeByte(index, id)
        writeByte(index + 1, id ushr Byte.SIZE_BITS)
        writeByte(index + 2, id ushr (2 * Byte.SIZE_BITS))
    }

    fun readGap(start: Int): Long {
        var offset = start
        var gap = 0
        var shift = 0
        while (true) {
            val byte = readByte(offset++)
            gap = gap or ((byte and DATA_MASK) shl shift)
            if (byte <= DATA_MASK) return (offset.toLong() shl Int.SIZE_BITS) or gap.toLong()
            shift += DATA_BITS
        }
    }

    fun writeGap(start: Int, gap: Int): Int {
        var offset = start
        var rest = gap
        while (rest > DATA_MASK) {
            writeByte(offset++, rest or CONTINUES)
            rest = rest ushr DATA_BITS
        }
        writeByte(offset++, rest)
        return offset
    }

    inline fun forEach(start: Int, signedCount: Int, visit: (Int) -> Unit) {
        var offset = start
        if (signedCount > 0) {
            repeat(signedCount) {
                visit(readAbsolute(offset))
                offset += ABSOLUTE_BYTES
            }
        } else {
            var factor = 0
            repeat(-signedCount) {
                val entry = readGap(offset)
                offset = (entry ushr Int.SIZE_BITS).toInt()
                factor += entry.toInt()
                visit(factor)
            }
        }
    }

    companion object {
        const val MAX_FACTORS = 1 shl 24
        const val ABSOLUTE_BYTES = 3

        // At most four 7-bit groups per ID. The total for a short row fits in one unsigned byte.
        const val MAX_GAP_ROW_SIZE = 48
        private const val SHIFT = 16
        private const val SIZE = 1 shl SHIFT
        private const val MASK = SIZE - 1
        private const val DATA_BITS = 7
        private const val CONTINUES = 1 shl DATA_BITS
        private const val DATA_MASK = CONTINUES - 1

        fun gapBytes(gap: Int): Int =
            (maxOf(1, Int.SIZE_BITS - gap.countLeadingZeroBits()) + DATA_BITS - 1) / DATA_BITS

        suspend fun SequenceScope<LocalSearchProblem?>.allocatePostingPages(size: Int): ClausePostingPages {
            val count = ((size.toLong() + MASK) ushr SHIFT).toInt()
            val pages = arrayOfNulls<ByteArray>(count)
            yield(null)
            for (i in pages.indices) {
                pages[i] = ByteArray(minOf(SIZE, size - (i shl SHIFT)))
                yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            return ClausePostingPages(pages as Array<ByteArray>)
        }
    }
}
