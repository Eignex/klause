package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.SharingMemoryObservation

internal class NativeBaseWatchPositions(factors: Array<out Factor>) {
    private val factorCount = factors.size
    private val packed = arrayOfNulls<ByteArray>(((factorCount.toLong() + PAGE_MASK) ushr PAGE_SHIFT).toInt())
    private var packedBytes = 0L
    private var wideRows = LongArray(0)
    private var wideStarts = IntArray(0)
    private val wide: IntArray

    init {
        var count = 0
        for (handle in factors.indices) {
            if ((factors[handle] as Clause).literals.size <= PACKED_LIMIT) continue
            if (wideRows.isEmpty()) {
                wideRows = LongArray(((factors.size.toLong() + 63L) ushr 6).toInt())
                wideStarts = IntArray(wideRows.size)
            }
            val group = handle ushr 6
            wideRows[group] = wideRows[group] or (1L shl (handle and 63))
            count++
        }
        var start = 0
        for (group in wideRows.indices) {
            wideStarts[group] = start
            start += wideRows[group].countOneBits()
        }
        wide = IntArray(2 * count)
    }

    operator fun get(handle: Int, slot: Int, length: Int): Int {
        val delta = if (length <= PACKED_LIMIT) {
            val value = packed[handle ushr PAGE_SHIFT]?.get(handle and PAGE_MASK)?.toInt() ?: 0
            (value ushr (4 * slot)) and 15
        } else wide[wideOffset(handle) + slot]
        // A zero-initialized row watches the first two literals.
        return delta xor slot
    }

    operator fun set(handle: Int, slot: Int, length: Int, position: Int) {
        val delta = position xor slot
        if (length <= PACKED_LIMIT) {
            val shift = 4 * slot
            val index = handle ushr PAGE_SHIFT
            val page = packed[index] ?: ByteArray(minOf(PAGE_SIZE, factorCount - (index shl PAGE_SHIFT))).also {
                packed[index] = it
                packedBytes += it.size
            }
            val offset = handle and PAGE_MASK
            page[offset] = ((page[offset].toInt() and (15 shl shift).inv()) or (delta shl shift)).toByte()
        } else {
            wide[wideOffset(handle) + slot] = delta
        }
    }

    private fun wideOffset(handle: Int): Int {
        val group = handle ushr 6
        val preceding = (1L shl (handle and 63)) - 1L
        return 2 * (wideStarts[group] + (wideRows[group] and preceding).countOneBits())
    }

    val primitiveBytes: Long get() = packedBytes + wideRows.size.toLong() * Long.SIZE_BYTES +
        (wideStarts.size.toLong() + wide.size) * Int.SIZE_BYTES

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.ownedPool(this, primitiveBytes - packedBytes, primitiveBytes - packedBytes)
        sample.ownedReferences(packed, packed.size.toLong(), true)
        for (page in packed) {
            sample.step()
            if (page != null) sample.owned(page, page.size.toLong(), true)
        }
    }

    private companion object {
        const val PACKED_LIMIT = 16
        const val PAGE_SHIFT = 10
        const val PAGE_SIZE = 1 shl PAGE_SHIFT
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}
