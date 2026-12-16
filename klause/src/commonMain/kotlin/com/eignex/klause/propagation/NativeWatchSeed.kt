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
    private val starts = IntArray(literalCount + 1)
    private val handles: Array<IntArray>
    private val units = IntArrayList()
    val unitCount: Int get() = units.size
    val populatedLiterals: Int
    val postingCount: Long get() = starts[literalCount].toUInt().toLong()
    val pageCount: Int get() = handles.size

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
        handles = Array(((postingCount + NATIVE_POSTING_MASK) ushr NATIVE_POSTING_SHIFT).toInt()) { page ->
            val start = page.toLong() shl NATIVE_POSTING_SHIFT
            IntArray(minOf(NATIVE_POSTING_SIZE.toLong(), postingCount - start).toInt())
        }
        for (handle in factors.indices) {
            val row = (factors[handle] as Clause).literals
            if (row.size < 2) continue
            add(row[0], handle)
            add(row[1], handle)
        }
        // The fill advanced each start to the end of its literal's range.
        starts.copyInto(starts, destinationOffset = 1, endIndex = literalCount)
        starts[0] = 0
    }

    private fun add(literal: Int, handle: Int) {
        val offset = starts[literal]++
        handles[offset ushr NATIVE_POSTING_SHIFT][offset and NATIVE_POSTING_MASK] = handle
    }

    fun unitAt(index: Int): Int = units[index]
    fun start(literal: Int): Int = starts[literal]
    fun capacity(literal: Int): Int = starts[literal + 1] - starts[literal]
    fun pageSize(page: Int): Int = handles[page].size

    fun posting(literal: Int, offset: Int): Long {
        val handle = handles[offset ushr NATIVE_POSTING_SHIFT][offset and NATIVE_POSTING_MASK]
        val row = (factors[handle] as Clause).literals
        return packNativeWatch(handle, row[if (row[0] == literal) 1 else 0])
    }

    val primitiveBytes: Long get() =
        (starts.size.toLong() + postingCount + units.borrowBackingArray().size) * Int.SIZE_BYTES

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.owned(this, primitiveBytes, protected = true, shared = shared)
        sample.ownedReferences(handles, handles.size.toLong(), true)
    }
}

internal const val NATIVE_POSTING_SHIFT = 10
internal const val NATIVE_POSTING_SIZE = 1 shl NATIVE_POSTING_SHIFT
internal const val NATIVE_POSTING_MASK = NATIVE_POSTING_SIZE - 1
