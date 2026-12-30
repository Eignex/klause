package com.eignex.klause.factor.table.internals

import com.eignex.klause.localsearch.LocalSearchStepBatch
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.funded
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.argsortBy

internal class ExtensionalSupportIndex private constructor(val columns: Array<Column>, val retainedBytes: Long) {
    // Sorting reads two rows per comparison. Keep both the row and its value unboxed.
    internal fun interface ColumnValue {
        operator fun invoke(row: Int): Long
    }

    internal class Column(
        internal val values: LongArray,
        internal val starts: IntArray,
        internal val rows: IntArray,
        internal val masks: LongArray,
        internal val words: Int,
        val retainedBytes: Long,
    ) {
        fun valueCount(lower: Long, upper: Long): Int =
            (partitionPoint(0, values.size) { values[it] <= upper } - lowerBound(lower)).coerceAtLeast(0)

        inline fun forEachValue(lower: Long, upper: Long, visit: (Long, Int) -> Unit) {
            var bucket = lowerBound(lower)
            while (bucket < values.size && values[bucket] <= upper) {
                visit(values[bucket], bucket)
                bucket++
            }
        }

        inline fun forEachWord(bucket: Int, visit: (Int, Long) -> Unit, poll: () -> Unit) {
            val start = starts[bucket]
            if (start >= 0) {
                for (i in start until sparseLimit(bucket)) {
                    poll()
                    val row = rows[i]
                    visit(row ushr 6, 1L shl (row and 63))
                }
            } else {
                val base = -start - 1
                for (i in 0 until words) {
                    poll()
                    if (masks[base + i] != 0L) visit(i, masks[base + i])
                }
            }
        }

        fun countLive(value: Long, live: (Int) -> Long, visit: () -> Boolean): Int? {
            val bucket = lowerBound(value)
            if (bucket == values.size || values[bucket] != value) return 0
            val start = starts[bucket]
            var count = 0
            if (start >= 0) {
                for (i in start until sparseLimit(bucket)) {
                    if (!visit()) return null
                    val row = rows[i]
                    if (live(row ushr 6) and (1L shl (row and 63)) != 0L) count++
                }
            } else {
                val base = -start - 1
                for (i in 0 until words) {
                    if (!visit()) return null
                    count += (live(i) and masks[base + i]).countOneBits()
                }
            }
            return count
        }

        internal fun sparseLimit(bucket: Int): Int {
            var end = bucket + 1
            while (end < starts.size && starts[end] < 0) end++
            return if (end < starts.size) starts[end] else rows.size
        }

        inline fun forEachRow(lower: Long, upper: Long, visit: (Int) -> Unit, poll: () -> Unit = {}) {
            var bucket = lowerBound(lower)
            while (bucket < values.size && values[bucket] <= upper) {
                poll()
                val start = starts[bucket]
                if (start >= 0) {
                    val limit = sparseLimit(bucket)
                    for (i in start until limit) {
                        poll()
                        visit(rows[i])
                    }
                } else {
                    val base = -start - 1
                    for (i in 0 until words) {
                        poll()
                        var bits = masks[base + i]
                        while (bits != 0L) {
                            visit((i shl 6) + bits.countTrailingZeroBits())
                            bits = bits and (bits - 1)
                        }
                    }
                }
                bucket++
            }
        }

        fun forEachRowSteps(lower: Long, upper: Long, visit: (Int) -> Unit): Sequence<Unit> = sequence {
            var bucket = lowerBound(lower)
            var work = 0
            while (bucket < values.size && values[bucket] <= upper) {
                val start = starts[bucket]
                if (start >= 0) {
                    val limit = sparseLimit(bucket)
                    for (i in start until limit) {
                        visit(rows[i])
                        if (++work == SUPPORT_TRAVERSAL_BATCH) {
                            yield(Unit)
                            work = 0
                        }
                    }
                } else {
                    val base = -start - 1
                    for (i in 0 until words) {
                        var bits = masks[base + i]
                        while (bits != 0L) {
                            visit((i shl 6) + bits.countTrailingZeroBits())
                            bits = bits and (bits - 1)
                        }
                        work += Long.SIZE_BITS
                        if (work >= SUPPORT_TRAVERSAL_BATCH) {
                            yield(Unit)
                            work = 0
                        }
                    }
                }
                bucket++
            }
        }

        internal fun lowerBound(value: Long): Int = partitionPoint(0, values.size) { values[it] < value }
    }

    companion object {
        fun build(
            tuples: LongArray,
            arity: Int,
            maxBytes: Long = SUPPORT_INDEX_MAX_BYTES,
            poll: () -> Unit = {},
        ): ExtensionalSupportIndex? = buildImpl(tuples, arity, maxBytes, poll)

        suspend fun SequenceScope<Boolean?>.buildFunded(
            tuples: LongArray,
            arity: Int,
            state: PropagationState,
            maxBytes: Long = SUPPORT_INDEX_MAX_BYTES,
            earlyStop: () -> Boolean = { false },
        ): ExtensionalSupportIndex? {
            return buildImpl(tuples, arity, maxBytes) {
                funded { state.checkFiniteWork() }
                if (earlyStop()) return null
            }
        }

        suspend fun SequenceScope<Unit>.buildSteps(
            tuples: LongArray,
            arity: Int,
            batch: LocalSearchStepBatch,
            maxBytes: Long = SUPPORT_INDEX_MAX_BYTES,
            earlyStop: () -> Boolean = { false },
        ): ExtensionalSupportIndex? {
            return buildImpl(tuples, arity, maxBytes) {
                if (earlyStop()) return null
                if (batch.isFull()) yield(Unit)
            }
        }

        private inline fun buildImpl(
            tuples: LongArray,
            arity: Int,
            maxBytes: Long,
            poll: () -> Unit,
        ): ExtensionalSupportIndex? {
            val columns = ArrayList<Column>(arity)
            var retained = 0L
            for (col in 0 until arity) {
                val column = buildColumnImpl(tuples.size / arity, maxBytes - retained, poll) { row ->
                    tuples[row * arity + col]
                } ?: return null
                columns.add(column)
                retained += column.retainedBytes
            }
            poll()
            return ExtensionalSupportIndex(columns.toTypedArray(), retained)
        }

        fun buildColumn(
            count: Int,
            maxBytes: Long = SUPPORT_INDEX_MAX_BYTES,
            poll: () -> Unit = {},
            value: ColumnValue,
        ): Column? = buildColumnImpl(count, maxBytes, poll, value)

        private inline fun buildColumnImpl(
            count: Int,
            maxBytes: Long,
            poll: () -> Unit,
            value: ColumnValue,
        ): Column? {
            poll()
            if (count.toLong() * 8 > maxBytes) return null
            val order = argsortBy(count) { a, b ->
                poll()
                value(a).compareTo(value(b))
            }
            val words = ((count.toLong() + 63) ushr 6).toInt()
            var buckets = 0
            var sparse = 0
            var dense = 0
            var i = 0
            while (i < count) {
                poll()
                val key = value(order[i])
                var end = i + 1
                while (end < count && value(order[end]) == key) {
                    poll()
                    end++
                }
                buckets++
                if (words.toLong() * 8 < (end - i).toLong() * 4) dense += words else sparse += end - i
                i = end
            }
            val bytes = buckets.toLong() * 12 + sparse.toLong() * 4 + dense.toLong() * 8
            if (bytes + count.toLong() * 8 > maxBytes) return null
            poll()
            val values = LongArray(buckets)
            val starts = IntArray(buckets)
            val rows = IntArray(sparse)
            val masks = LongArray(dense)
            var bucket = 0
            var rowSlot = 0
            var maskSlot = 0
            i = 0
            while (i < count) {
                poll()
                val key = value(order[i])
                var end = i + 1
                while (end < count && value(order[end]) == key) {
                    poll()
                    end++
                }
                values[bucket] = key
                if (words.toLong() * 8 < (end - i).toLong() * 4) {
                    starts[bucket] = -maskSlot - 1
                    for (k in i until end) {
                        poll()
                        val row = order[k]
                        val slot = maskSlot + (row ushr 6)
                        masks[slot] = masks[slot] or (1L shl (row and 63))
                    }
                    maskSlot += words
                } else {
                    starts[bucket] = rowSlot
                    for (k in i until end) {
                        poll()
                        rows[rowSlot++] = order[k]
                    }
                }
                bucket++
                i = end
            }
            poll()
            return Column(values, starts, rows, masks, words, bytes)
        }
    }
}

internal inline fun setBitRange(bits: LongArray, first: Int, last: Int, poll: () -> Unit) {
    val firstWord = first ushr 6
    val lastWord = last ushr 6
    val firstMask = -1L shl (first and 63)
    val lastMask = -1L ushr (63 - (last and 63))
    if (firstWord == lastWord) {
        bits[firstWord] = bits[firstWord] or (firstMask and lastMask)
    } else {
        bits[firstWord] = bits[firstWord] or firstMask
        for (word in firstWord + 1 until lastWord) {
            poll()
            bits[word] = -1L
        }
        bits[lastWord] = bits[lastWord] or lastMask
    }
}

internal fun setBitRange(state: PropagationState, bits: LongArray, first: Int, last: Int) =
    setBitRange(bits, first, last) { state.checkFiniteWork() }

// The lowest set bit of the first `words` words, or -1 when they are empty.
internal inline fun firstSetBit(bits: LongArray, words: Int, poll: () -> Unit): Int {
    for (w in 0 until words) {
        poll()
        if (bits[w] != 0L) return (w shl 6) + bits[w].countTrailingZeroBits()
    }
    return -1
}

internal fun firstSetBit(state: PropagationState, bits: LongArray, words: Int): Int =
    firstSetBit(bits, words) { state.checkFiniteWork() }

// The highest set bit of the first `words` words, or -1 when they are empty.
internal inline fun lastSetBit(bits: LongArray, words: Int, poll: () -> Unit): Int {
    for (w in words - 1 downTo 0) {
        poll()
        if (bits[w] != 0L) return (w shl 6) + (63 - bits[w].countLeadingZeroBits())
    }
    return -1
}

internal fun lastSetBit(state: PropagationState, bits: LongArray, words: Int): Int =
    lastSetBit(bits, words) { state.checkFiniteWork() }

// Visits the positions of `seq` whose variable is in `dirty`; a variable may occupy several.
internal inline fun forEachDirtyPosition(
    state: PropagationState,
    seq: IntArray,
    dirty: IntArray,
    visit: (Int) -> Unit,
) {
    for (i in seq.indices) {
        state.checkFiniteWork()
        val v = seq[i]
        for (d in dirty) {
            state.checkFiniteWork()
            if (d == v) {
                visit(i)
                break
            }
        }
    }
}
