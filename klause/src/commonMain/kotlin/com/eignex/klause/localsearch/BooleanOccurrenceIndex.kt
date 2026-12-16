package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray
import kotlin.jvm.JvmInline
import kotlin.math.abs

@JvmInline
internal value class FactorOccurrences private constructor(private val row: Any) {
    constructor(ids: IntArray) : this(row = ids)
    constructor(start: Int, size: Int) : this(row = start until start + size)
    constructor(slice: PackedPostingSlice) : this(row = slice)

    val size: Int get() = when (row) {
        is IntArray -> row.size
        is PackedPostingSlice -> row.size
        else -> (row as IntRange).let { it.last - it.first + 1 }
    }

    operator fun get(index: Int): Int = when (row) {
        is IntArray -> row[index]
        is PackedPostingSlice -> row[index]
        else -> (row as IntRange).first + index
    }

    fun isEmpty(): Boolean = size == 0

    operator fun iterator(): IntIterator = when (row) {
        is IntArray -> row.iterator()
        is PackedPostingSlice -> row.iterator()
        else -> (row as IntRange).iterator()
    }

    inline fun forEach(visit: (Int) -> Unit) {
        when (val ids = row) {
            is IntArray -> for (id in ids) visit(id)
            is PackedPostingSlice -> ids.forEach(visit)
            else -> for (id in ids as IntRange) visit(id)
        }
    }

    inline fun any(predicate: (Int) -> Boolean): Boolean {
        forEach { if (predicate(it)) return true }
        return false
    }
}

internal class BooleanOccurrenceIndex private constructor(
    private val starts: IntArray?,
    private val counts: IntArray?,
    private val rows: Array<IntArray>,
    private val clauseRows: PackedClauseOccurrences? = null,
) {
    val arrays: Array<IntArray> by lazy {
        clauseRows?.let { return@lazy it.toArrays() }
        if (starts == null) rows else Array(starts.size) { variable ->
            val start = starts[variable]
            if (start < 0) rows[start.inv()] else {
                val count = checkNotNull(counts)[variable]
                if (count == 0) emptyIntArray() else IntArray(count) { start + it }
            }
        }
    }

    operator fun get(variable: Int): FactorOccurrences {
        clauseRows?.let { return it[variable] }
        val offsets = starts ?: return FactorOccurrences(rows[variable])
        val start = offsets[variable]
        return if (start < 0) FactorOccurrences(rows[start.inv()])
        else FactorOccurrences(start, checkNotNull(counts)[variable])
    }

    inline fun forEach(variable: Int, visit: (Int) -> Unit) {
        clauseRows?.let {
            it.forEach(variable, visit)
            return
        }
        val offsets = starts
        if (offsets == null) {
            rows[variable].forEach(visit)
        } else {
            val start = offsets[variable]
            if (start < 0) {
                rows[start.inv()].forEach(visit)
            } else {
                val end = start + checkNotNull(counts)[variable]
                for (id in start until end) visit(id)
            }
        }
    }

    internal class Builder(
        private val positions: IntArray,
        private var counts: IntArray,
        private val clauseFactorCount: Int?,
    ) {
        private var clauseRows: PackedClauseOccurrences? = null
        private var clausePrevious: IntArray? = null
        private var gapLengths = if (clauseFactorCount != null && clauseFactorCount <= ClausePostingPages.MAX_FACTORS) {
            ByteArray(positions.size)
        } else null
        private var ranges = false
        private lateinit var rows: Array<IntArray?>

        fun count(variable: Int, factor: Int) {
            val stamp = factor + 1
            val previous = positions[variable]
            if (previous == stamp) return
            positions[variable] = stamp
            val count = counts[variable]
            gapLengths?.let { lengths ->
                if (abs(count) < ClausePostingPages.MAX_GAP_ROW_SIZE) {
                    val gap = if (previous == 0) factor else stamp - previous
                    lengths[variable] = (lengths[variable] + ClausePostingPages.gapBytes(gap)).toByte()
                }
            }
            // A negative count remembers that the row crossed a gap.
            counts[variable] = when {
                count < 0 -> count - 1
                count == 0 || stamp == previous + 1 -> count + 1
                else -> -count - 1
            }
        }

        suspend fun SequenceScope<LocalSearchProblem?>.allocate() {
            if (clauseFactorCount != null && clauseFactorCount <= ClausePostingPages.MAX_FACTORS &&
                allocateClauseRows(clauseFactorCount)
            ) return
            gapLengths = null
            var scatteredCount = 0
            var rangePostings = 0L
            for (from in positions.indices step PROJECTION_BATCH) {
                for (variable in from until from + minOf(PROJECTION_BATCH, positions.size - from)) {
                    val count = counts[variable]
                    if (count < 0) scatteredCount++ else rangePostings += count
                }
                yield(null)
            }
            // Charge the range columns against the removed postings and row references, before array headers.
            ranges = rangePostings >= positions.size.toLong() + scatteredCount
            rows = arrayOfNulls(if (ranges) scatteredCount else positions.size)
            yield(null)
            var next = 0
            for (from in positions.indices step PROJECTION_BATCH) {
                for (variable in from until from + minOf(PROJECTION_BATCH, positions.size - from)) {
                    val count = counts[variable]
                    if (ranges && count >= 0) {
                        positions[variable] -= count
                    } else {
                        rows[next] = if (count == 0) emptyIntArray() else IntArray(abs(count))
                        positions[variable] = next.inv()
                        counts[variable] = 0
                        next++
                    }
                }
                yield(null)
            }
        }

        private suspend fun SequenceScope<LocalSearchProblem?>.allocateClauseRows(factorCount: Int): Boolean {
            val shift = maxOf(0, factorCount - 1).countLeadingZeroBits() - 1
            val lengthMask = Int.MAX_VALUE ushr (Int.SIZE_BITS - 1 - shift)
            var explicit = 0
            var payloadBytes = 0L
            var absolutePayloadBytes = 0L
            for (from in counts.indices step PROJECTION_BATCH) {
                for (variable in from until from + minOf(PROJECTION_BATCH, counts.size - from)) {
                    val count = counts[variable]
                    if (count !in 0..lengthMask) explicit++
                    if (count < 0) {
                        payloadBytes += postingBytes(variable, -count)
                        absolutePayloadBytes += ClausePostingPages.ABSOLUTE_BYTES * -count.toLong()
                    }
                }
                yield(null)
            }
            if (payloadBytes > Int.MAX_VALUE) return false
            projectionHeapCensus(
                "posting plan variables=${positions.size} exceptionalRows=$explicit " +
                    "payloadBytes=$payloadBytes absolutePayloadBytes=$absolutePayloadBytes",
            )

            val starts = IntArray(explicit)
            yield(null)
            val sizes = IntArray(explicit)
            yield(null)
            var row = 0
            var offset = 0
            for (from in counts.indices step PROJECTION_BATCH) {
                for (variable in from until from + minOf(PROJECTION_BATCH, counts.size - from)) {
                    val count = counts[variable]
                    if (count in 0..lengthMask) {
                        val first = positions[variable] - count
                        positions[variable] = (first shl shift) or count
                    } else {
                        val length = abs(count)
                        starts[row] = if (count < 0) offset else (positions[variable] - length).inv()
                        sizes[row] = if (count < 0) {
                            val bytes = postingBytes(variable, length)
                            offset += bytes.toInt()
                            if (bytes < ClausePostingPages.ABSOLUTE_BYTES.toLong() * length) -length else length
                        } else length
                        positions[variable] = row.inv()
                        row++
                    }
                }
                yield(null)
            }
            counts = emptyIntArray()
            gapLengths = null
            yield(null)
            clausePrevious = IntArray(explicit)
            yield(null)
            projectionHeapCensus("posting allocation entry scratchBytes=${explicit.toLong() * Int.SIZE_BYTES}")
            val postings = with(ClausePostingPages) { allocatePostingPages(payloadBytes.toInt()) }
            clauseRows = PackedClauseOccurrences(positions, starts, sizes, shift, postings)
            return true
        }

        private fun postingBytes(variable: Int, count: Int): Long {
            val absoluteBytes = count.toLong() * ClausePostingPages.ABSOLUTE_BYTES
            if (count > ClausePostingPages.MAX_GAP_ROW_SIZE) return absoluteBytes
            val compressedBytes = checkNotNull(gapLengths)[variable].toInt() and 0xff
            return minOf(compressedBytes.toLong(), absoluteBytes)
        }

        fun append(variable: Int, factor: Int) {
            clauseRows?.let { packed ->
                packed.append(variable, factor, checkNotNull(clausePrevious))
                return
            }
            val start = positions[variable]
            if (start >= 0) return
            val row = checkNotNull(rows[start.inv()])
            val count = counts[variable]
            if (count > 0 && row[count - 1] == factor) return
            row[count] = factor
            counts[variable] = count + 1
        }

        suspend fun SequenceScope<LocalSearchProblem?>.finish() {
            clausePrevious = null
            clauseRows?.let { with(it) { finishPostingRows() } }
        }

        fun build(): BooleanOccurrenceIndex {
            clauseRows?.let { return BooleanOccurrenceIndex(null, null, emptyArray(), it) }
            @Suppress("UNCHECKED_CAST")
            val filled = rows as Array<IntArray>
            return if (ranges) BooleanOccurrenceIndex(positions, counts, filled)
            else BooleanOccurrenceIndex(null, null, filled)
        }
    }
}
