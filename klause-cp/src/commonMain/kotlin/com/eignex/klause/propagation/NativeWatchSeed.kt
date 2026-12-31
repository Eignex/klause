package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.solver.search.packWatchPosting
import com.eignex.util.collections.IntArrayList

// Source-order postings contain only the clause handle. The first pair supplies the original blocker.
@InternalKlauseApi
class NativeWatchSeed private constructor(
    private val factors: Array<out Factor>,
    val literalCount: Int,
    private val shared: Boolean,
    private val starts: IntArray,
    private val handles: NativePostingHandles,
    private val units: IntArrayList,
    val populatedLiterals: Int,
) {
    val baseCount: Int get() = factors.size
    val unitCount: Int get() = units.size
    val postingCount: Long get() = starts[literalCount].toUInt().toLong()
    val pageCount: Int get() = handles.pageCount
    val isCompact: Boolean get() = handles.compact

    constructor(factors: Array<out Factor>, literalCount: Int, shared: Boolean = false) :
        this(Builder(factors, literalCount, shared).apply { buildClausal() })

    private constructor(builder: Builder) : this(
        builder.factors, builder.literalCount, builder.shared, builder.starts, builder.handles, builder.units,
        builder.populated,
    )

    fun unitAt(index: Int): Int = units[index]
    fun start(literal: Int): Int = starts[literal]
    fun capacity(literal: Int): Int = starts[literal + 1] - starts[literal]
    fun pageSize(page: Int): Int = handles.pageSize(page)
    fun handlePage(offset: Int): IntArray = handles.page(offset)
    fun handleAt(offset: Int): Int = handles[offset]

    fun posting(literal: Int, offset: Int): Long {
        val handle = handles[offset]
        val row = (factors[handle] as Clause).literals
        val first = row[0]
        val blocker = if (first == literal) row[1] else first
        return packWatchPosting(blocker = blocker, clause = handle, binary = row.size == 2)
    }

    private class Builder(val factors: Array<out Factor>, val literalCount: Int, val shared: Boolean) {
        val starts = IntArray(literalCount + 1)
        val units = IntArrayList()
        lateinit var handles: NativePostingHandles
        var populated = 0
            private set
        private var end = 0

        private fun count(handle: Int, row: IntArray) {
            when (row.size) {
                0 -> Unit
                1 -> units.add(handle)
                else -> {
                    starts[row[0]]++
                    starts[row[1]]++
                }
            }
        }

        private fun prefix(literal: Int) {
            val count = starts[literal]
            if (count != 0) populated++
            starts[literal] = end
            end += count
        }

        private fun fill(handle: Int, row: IntArray) {
            if (row.size < 2) return
            handles.writeFresh(starts[row[0]]++, handle)
            handles.writeFresh(starts[row[1]]++, handle)
        }

        private fun restoreStarts() {
            // The fill advances each start to the end of its literal's range.
            starts.copyInto(starts, destinationOffset = 1, endIndex = literalCount)
            starts[0] = 0
        }

        fun buildClausal() {
            for (handle in factors.indices) count(handle, (factors[handle] as Clause).literals)
            for (literal in 0 until literalCount) prefix(literal)
            handles = NativePostingHandles(end.toUInt().toLong(), compact = shared && factors.size <= (1 shl 24))
            for (handle in factors.indices) fill(handle, (factors[handle] as Clause).literals)
            restoreStarts()
        }

        internal fun prepareMixed(visits: MixedClausePreparation): Sequence<NativeWatchSeed?> = sequence {
            for (handle in factors.indices) {
                val factor = factors[handle]
                if (factor is Clause && factor.literals.size >= 2) count(handle, factor.literals)
                if (visits.visit()) yield(null)
            }
            for (literal in 0 until literalCount) {
                prefix(literal)
                if (visits.visit()) yield(null)
            }
            val postings = NativePostingHandles.preparation(end.toUInt().toLong(), factors.size <= (1 shl 24), visits)
            for (result in postings) {
                if (result != null) handles = result
                yield(null)
            }
            for (handle in factors.indices) {
                val factor = factors[handle]
                val watched = factor is Clause && factor.literals.size >= 2
                if (watched) fill(handle, factor.literals)
                if (visits.visit(if (watched) 3L else 1L)) yield(null)
            }
            for (literal in literalCount downTo 1) {
                starts[literal] = starts[literal - 1]
                if (visits.visit()) yield(null)
            }
            starts[0] = 0
            yield(NativeWatchSeed(this@Builder))
        }
    }

    internal companion object {
        // Unit and empty clauses enter staged propagation's root queue with their source IDs.
        internal fun prepareMixed(
            factors: Array<out Factor>,
            literalCount: Int,
            visits: MixedClausePreparation,
        ): Sequence<NativeWatchSeed?> = sequence {
            yieldAll(Builder(factors, literalCount, shared = false).prepareMixed(visits))
        }
    }
}

internal class NativePostingHandles private constructor(
    private val count: Long,
    val compact: Boolean,
    private val pages: Array<IntArray>,
) {
    constructor(count: Long, compact: Boolean) : this(count, compact, Array(pageCount(count)) { page ->
        newPage(count, compact, page)
    })

    val pageCount: Int get() = pages.size

    fun pageSize(page: Int): Int = pageSize(count, page)

    fun page(offset: Int): IntArray = pages[offset ushr NATIVE_POSTING_SHIFT]

    fun writeFresh(offset: Int, handle: Int) {
        val page = pages[offset ushr NATIVE_POSTING_SHIFT]
        val entry = offset and NATIVE_POSTING_MASK
        if (!compact) {
            page[entry] = handle
            return
        }
        val byte = 3 * entry
        val word = byte ushr 2
        val shift = (byte and 3) shl 3
        page[word] = page[word] or (handle shl shift)
        if (shift > 8) page[word + 1] = page[word + 1] or (handle ushr (32 - shift))
    }

    operator fun get(offset: Int): Int {
        val page = pages[offset ushr NATIVE_POSTING_SHIFT]
        val entry = offset and NATIVE_POSTING_MASK
        return if (compact) readCompactPostingHandle(page, entry) else page[entry]
    }

    companion object {
        fun preparation(
            count: Long,
            compact: Boolean,
            visits: MixedClausePreparation,
        ): Sequence<NativePostingHandles?> = sequence {
            val pages = arrayOfNulls<IntArray>(pageCount(count))
            yield(null)
            for (page in pages.indices) {
                pages[page] = newPage(count, compact, page)
                if (visits.visit()) yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            yield(NativePostingHandles(count, compact, pages as Array<IntArray>))
        }

        private fun pageCount(count: Long): Int = ((count + NATIVE_POSTING_MASK) ushr NATIVE_POSTING_SHIFT).toInt()

        private fun pageSize(count: Long, page: Int): Int =
            minOf(NATIVE_POSTING_SIZE.toLong(), count - (page.toLong() shl NATIVE_POSTING_SHIFT)).toInt()

        private fun newPage(count: Long, compact: Boolean, page: Int): IntArray {
            val entries = pageSize(count, page)
            return IntArray(if (compact) (3 * entries + 3) ushr 2 else entries)
        }
    }
}

internal const val NATIVE_POSTING_SHIFT = 10
internal const val NATIVE_POSTING_SIZE = 1 shl NATIVE_POSTING_SHIFT
internal const val NATIVE_POSTING_MASK = NATIVE_POSTING_SIZE - 1

internal fun readCompactPostingHandle(page: IntArray, slot: Int): Int {
    val byte = slot + (slot shl 1)
    val word = byte ushr 2
    val shift = (byte and 3) shl 3
    val head = page[word] ushr shift
    return (if (shift > 8) head or (page[word + 1] shl (32 - shift)) else head) and 0xffffff
}
