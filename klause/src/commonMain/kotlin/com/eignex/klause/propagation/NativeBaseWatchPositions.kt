package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.util.PagedByteColumn
import com.eignex.klause.util.SharingMemoryObservation

internal class NativeBaseWatchPositions private constructor(
    factorCount: Int,
    private val wideRows: LongArray,
    private val wideStarts: IntArray,
    private val wide: IntArray,
) {
    private var packedPages: PagedByteColumn? = PagedByteColumn(factorCount)
    private var contiguous: ByteArray? = null

    constructor(factors: Array<out Factor>) : this(Builder(factors).apply { buildClausal() })

    private constructor(builder: Builder) : this(
        builder.factors.size, builder.wideRows, builder.wideStarts, IntArray(2 * builder.count),
    )

    operator fun get(handle: Int, slot: Int, length: Int): Int {
        val delta = if (length <= PACKED_LIMIT) {
            val packed = contiguous?.get(handle) ?: checkNotNull(packedPages)[handle]
            (packed.toInt() ushr (4 * slot)) and 15
        } else wide[wideOffset(handle) + slot]
        // A zero-initialized row watches the first two literals.
        return delta xor slot
    }

    fun move(handle: Int, slot: Int, length: Int, position: Int): Long {
        val delta = position xor slot
        if (length > PACKED_LIMIT) {
            wide[wideOffset(handle) + slot] = delta
            return 0L
        }
        val shift = 4 * slot
        val keepOther = (15 shl shift).inv()
        val moved = delta shl shift
        val dense = contiguous
        if (dense != null) {
            dense[handle] = ((dense[handle].toInt() and keepOther) or moved).toByte()
            return 0L
        }
        val pages = checkNotNull(packedPages)
        pages[handle] = ((pages[handle].toInt() and keepOther) or moved).toByte()
        val promoted = pages.copyFullyAllocatedPages(MAX_CONTIGUOUS_BYTES) ?: return 0L
        // The separate pages are already paid for. Charge only the bounded replacement array and copy.
        contiguous = promoted
        packedPages = null
        return promoted.size * 2L + 4L
    }

    private fun wideOffset(handle: Int): Int {
        val group = handle ushr 6
        val preceding = (1L shl (handle and 63)) - 1L
        return 2 * (wideStarts[group] + (wideRows[group] and preceding).countOneBits())
    }

    private val wideBytes: Long get() = wideRows.size.toLong() * Long.SIZE_BYTES +
        (wideStarts.size.toLong() + wide.size) * Int.SIZE_BYTES

    val primitiveBytes: Long get() = wideBytes +
        (contiguous?.size?.toLong() ?: checkNotNull(packedPages).primitiveBytes)

    fun sharingMemory(sample: SharingMemoryObservation) {
        sample.ownedPool(this, wideBytes, wideBytes)
        sample.ownedReferences(this, 1L, true)
        val dense = contiguous
        if (dense != null) sample.owned(dense, dense.size.toLong(), true)
        else checkNotNull(packedPages).sharingMemory(sample)
    }

    private class Builder(val factors: Array<out Factor>) {
        var wideRows = LongArray(0)
            private set
        var wideStarts = IntArray(0)
            private set
        var count = 0
            private set
        private var start = 0

        private fun record(handle: Int) {
            if (wideRows.isEmpty()) {
                wideRows = LongArray(((factors.size.toLong() + 63L) ushr 6).toInt())
                wideStarts = IntArray(wideRows.size)
            }
            val group = handle ushr 6
            wideRows[group] = wideRows[group] or (1L shl (handle and 63))
            count++
        }

        private fun place(group: Int) {
            wideStarts[group] = start
            start += wideRows[group].countOneBits()
        }

        fun buildClausal() {
            for (handle in factors.indices) {
                if ((factors[handle] as Clause).literals.size > PACKED_LIMIT) record(handle)
            }
            for (group in wideRows.indices) place(group)
        }

        fun prepareMixed(visits: MixedClausePreparation): Sequence<NativeBaseWatchPositions?> = sequence {
            for (handle in factors.indices) {
                val factor = factors[handle]
                if (factor is Clause && factor.literals.size > PACKED_LIMIT) record(handle)
                if (visits.visit()) yield(null)
            }
            for (group in wideRows.indices) {
                place(group)
                if (visits.visit()) yield(null)
            }
            yield(NativeBaseWatchPositions(this@Builder))
        }
    }

    companion object {
        private const val PACKED_LIMIT = 16
        private const val MAX_CONTIGUOUS_BYTES = 2_048

        fun prepareMixed(
            factors: Array<out Factor>,
            visits: MixedClausePreparation,
        ): Sequence<NativeBaseWatchPositions?> = Builder(factors).prepareMixed(visits)
    }
}
