package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyIntArray
import kotlin.jvm.JvmInline
import kotlin.math.abs

@JvmInline
internal value class FactorOccurrences private constructor(private val row: Any) {
    constructor(ids: IntArray) : this(row = ids)
    constructor(start: Int, size: Int) : this(row = start until start + size)

    val size: Int get() = if (row is IntArray) row.size else (row as IntRange).let { it.last - it.first + 1 }

    operator fun get(index: Int): Int = if (row is IntArray) row[index] else (row as IntRange).first + index

    fun isEmpty(): Boolean = size == 0

    operator fun iterator(): IntIterator = if (row is IntArray) row.iterator() else (row as IntRange).iterator()

    inline fun forEach(visit: (Int) -> Unit) {
        val ids = row
        if (ids is IntArray) {
            for (id in ids) visit(id)
        } else {
            for (id in ids as IntRange) visit(id)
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
) {
    val arrays: Array<IntArray> by lazy {
        if (starts == null) rows else Array(starts.size) { variable ->
            val start = starts[variable]
            if (start < 0) rows[start.inv()] else {
                val count = checkNotNull(counts)[variable]
                if (count == 0) emptyIntArray() else IntArray(count) { start + it }
            }
        }
    }

    operator fun get(variable: Int): FactorOccurrences {
        val offsets = starts ?: return FactorOccurrences(rows[variable])
        val start = offsets[variable]
        return if (start < 0) FactorOccurrences(rows[start.inv()])
        else FactorOccurrences(start, checkNotNull(counts)[variable])
    }

    inline fun forEach(variable: Int, visit: (Int) -> Unit) {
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
        private val counts: IntArray,
    ) {
        private var ranges = false
        private lateinit var rows: Array<IntArray?>

        fun count(variable: Int, factor: Int) {
            val stamp = factor + 1
            val previous = positions[variable]
            if (previous == stamp) return
            positions[variable] = stamp
            val count = counts[variable]
            // A negative count remembers that the row crossed a gap.
            counts[variable] = when {
                count < 0 -> count - 1
                count == 0 || stamp == previous + 1 -> count + 1
                else -> -count - 1
            }
        }

        suspend fun SequenceScope<LocalSearchProblem?>.allocate() {
            var scatteredCount = 0
            var rangeCount = 0
            var rangePostings = 0L
            var scatteredBytes = 0L
            var rangeBytes = 0L
            for (from in positions.indices step PROJECTION_BATCH) {
                for (variable in from until from + minOf(PROJECTION_BATCH, positions.size - from)) {
                    val count = counts[variable]
                    if (count < 0) {
                        scatteredCount++
                        scatteredBytes += estimatedArrayBytes(abs(count))
                    } else if (count > 0) {
                        rangeCount++
                        rangePostings += count
                        rangeBytes += estimatedArrayBytes(count)
                    }
                }
                yield(null)
            }
            // Charge the range columns against the removed postings and row references, before array headers.
            ranges = rangePostings >= positions.size.toLong() + scatteredCount
            val explicitBytes = estimatedArrayBytes(positions.size) + scatteredBytes + rangeBytes
            val compactBytes = 2 * estimatedArrayBytes(positions.size) + estimatedArrayBytes(scatteredCount) + scatteredBytes
            projectionHeapCensus(
                "bool row shape vars=${positions.size} rangeRows=$rangeCount gapRows=$scatteredCount rangePostings=" +
                    "$rangePostings ranges=$ranges explicitBytes=$explicitBytes compactBytes=$compactBytes",
            )
            rows = arrayOfNulls(if (ranges) scatteredCount else positions.size)
            yield(null)
            var next = 0
            for (from in positions.indices step PROJECTION_BATCH) {
                if (positions.size > 262_144 && from % 262_144 == 0) {
                    projectionHeapCensus("row payloads next=$from total=${positions.size} arrays=$next")
                }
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

        private fun estimatedArrayBytes(entries: Int): Long = 16L + ((4L * entries + 7L) and -8L)

        fun append(variable: Int, factor: Int) {
            val start = positions[variable]
            if (start >= 0) return
            val row = checkNotNull(rows[start.inv()])
            val count = counts[variable]
            if (count > 0 && row[count - 1] == factor) return
            row[count] = factor
            counts[variable] = count + 1
        }

        fun build(): BooleanOccurrenceIndex {
            @Suppress("UNCHECKED_CAST")
            val filled = rows as Array<IntArray>
            return if (ranges) BooleanOccurrenceIndex(positions, counts, filled)
            else BooleanOccurrenceIndex(null, null, filled)
        }
    }
}
