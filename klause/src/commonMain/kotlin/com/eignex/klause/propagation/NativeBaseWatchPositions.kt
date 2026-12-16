package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.PagedByteColumn
import com.eignex.klause.util.SharingMemoryObservation

internal class NativeBaseWatchPositions(factors: Array<out Factor>) {
    private val packed = PagedByteColumn(factors.size)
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
            (packed[handle].toInt() ushr (4 * slot)) and 15
        } else wide[wideOffset(handle) + slot]
        // A zero-initialized row watches the first two literals.
        return delta xor slot
    }

    operator fun set(handle: Int, slot: Int, length: Int, position: Int) {
        val delta = position xor slot
        if (length <= PACKED_LIMIT) {
            val shift = 4 * slot
            packed[handle] = ((packed[handle].toInt() and (15 shl shift).inv()) or (delta shl shift)).toByte()
        } else {
            wide[wideOffset(handle) + slot] = delta
        }
    }

    private fun wideOffset(handle: Int): Int {
        val group = handle ushr 6
        val preceding = (1L shl (handle and 63)) - 1L
        return 2 * (wideStarts[group] + (wideRows[group] and preceding).countOneBits())
    }

    private val wideBytes: Long get() = wideRows.size.toLong() * Long.SIZE_BYTES +
        (wideStarts.size.toLong() + wide.size) * Int.SIZE_BYTES

    val primitiveBytes: Long get() = packed.primitiveBytes + wideBytes

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.ownedPool(this, wideBytes, wideBytes)
        packed.sharingMemory(sample)
    }

    private companion object {
        const val PACKED_LIMIT = 16
    }
}
