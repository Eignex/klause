package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// Source-order postings contain only the clause handle. The first pair supplies the original blocker.
internal class NativeWatchSeed(
    private val factors: Array<out Factor>,
    val literalCount: Int,
    private val shared: Boolean = false,
) {
    val baseCount: Int get() = factors.size
    private val diagnostic = startRootWatchDiagnostic(shared, factors.size, literalCount)
    private val starts = IntArray(literalCount + 1)
    private val handles: NativePostingHandles
    private val units = IntArrayList()
    val unitCount: Int get() = units.size
    val populatedLiterals: Int
    val postingCount: Long get() = starts[literalCount].toUInt().toLong()
    val pageCount: Int get() = handles.pageCount

    init {
        for (handle in factors.indices) {
            val row = (factors[handle] as Clause).literals
            when (row.size) {
                0 -> Unit
                1 -> units.add(handle)
                else -> {
                    starts[row[0]]++
                    starts[row[1]]++
                }
            }
        }
        var populated = 0
        var end = 0
        for (literal in 0 until literalCount) {
            val count = starts[literal]
            if (count != 0) populated++
            starts[literal] = end
            end += count
        }
        starts[literalCount] = end
        populatedLiterals = populated
        if (diagnostic) rootWatchDiagnostic("counts starts=${starts.size} units=$unitCount postings=$postingCount", true)
        handles = NativePostingHandles(postingCount, compact = shared && baseCount <= (1 shl 24))
        for (handle in factors.indices) {
            val row = (factors[handle] as Clause).literals
            if (row.size < 2) continue
            add(row[0], handle)
            add(row[1], handle)
        }
        // The fill advanced each start to the end of its literal's range.
        starts.copyInto(starts, destinationOffset = 1, endIndex = literalCount)
        starts[0] = 0
        if (diagnostic) rootWatchDiagnostic("published primitiveBytes=$primitiveBytes pages=$pageCount")
    }

    private fun add(literal: Int, handle: Int) {
        val offset = starts[literal]++
        handles.writeFresh(offset, handle)
    }

    fun unitAt(index: Int): Int = units[index]
    fun start(literal: Int): Int = starts[literal]
    fun capacity(literal: Int): Int = starts[literal + 1] - starts[literal]
    fun pageSize(page: Int): Int = handles.pageSize(page)

    fun posting(literal: Int, offset: Int): Long {
        val handle = handles[offset]
        val row = (factors[handle] as Clause).literals
        return packNativeWatch(handle, row[if (row[0] == literal) 1 else 0])
    }

    val primitiveBytes: Long get() =
        (starts.size.toLong() + units.borrowBackingArray().size) * Int.SIZE_BYTES + handles.primitiveBytes

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(this, primitiveBytes, protected = true, shared = shared)
        handles.sharingMemory(sample)
    }
}

internal class NativePostingHandles(private val count: Long, private val compact: Boolean) {
    val pageCount: Int = ((count + NATIVE_POSTING_MASK) ushr NATIVE_POSTING_SHIFT).toInt()
    private val pages = Array(pageCount) { page ->
        val entries = pageSize(page)
        IntArray(if (compact) (3 * entries + 3) ushr 2 else entries)
    }

    // A compact page starts on a word boundary. Only the last page can need padding.
    val primitiveBytes: Long get() = if (compact) (3L * count + 3L) and -4L else Int.SIZE_BYTES * count

    fun pageSize(page: Int): Int =
        minOf(NATIVE_POSTING_SIZE.toLong(), count - (page.toLong() shl NATIVE_POSTING_SHIFT)).toInt()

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
        if (!compact) return page[entry]
        val byte = 3 * entry
        val word = byte ushr 2
        val shift = (byte and 3) shl 3
        val head = page[word] ushr shift
        return (if (shift > 8) head or (page[word + 1] shl (32 - shift)) else head) and 0xffffff
    }

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.ownedReferences(pages, pageCount.toLong(), true)
    }
}

internal const val NATIVE_POSTING_SHIFT = 10
internal const val NATIVE_POSTING_SIZE = 1 shl NATIVE_POSTING_SHIFT
internal const val NATIVE_POSTING_MASK = NATIVE_POSTING_SIZE - 1

internal expect fun startRootWatchDiagnostic(shared: Boolean, factors: Int, literals: Int): Boolean

internal expect fun rootWatchDiagnostic(stage: String, histogram: Boolean = false)
