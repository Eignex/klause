package com.eignex.klause.solver.search

import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.MutableIntLongMap

// Per-recipient registration handle for a [SearchSession]'s [BooleanWatchIndex].
internal class BooleanWatchHandle internal constructor(
    private val index: BooleanWatchIndex,
    private val recipient: Int,
) {
    fun watch(variable: Int) {
        index.watch(recipient, variable)
    }
}

// Per-variable map from Boolean variable id to the subset of fixed assertion recipients watching it.
// Uses 1 byte per variable for up to 8 recipients, 8 bytes per variable for 9..64 recipients, and
// per-recipient [DynamicBits] above 64 so delivery visits only interested recipients without capping
// the component count.
internal class BooleanWatchIndex(private val recipients: List<SearchComponent>) {
    val recipientCount: Int = recipients.size
    internal val usesByteMasks: Boolean = recipientCount <= Byte.SIZE_BITS
    internal val usesLongMasks: Boolean = !usesByteMasks && recipientCount <= Long.SIZE_BITS

    internal var byteMasks: ByteArray = EMPTY_BYTE_ARRAY
        private set
    internal var longMasks: LongArray = EMPTY_LONG_ARRAY
        private set
    internal var sparseMasks: MutableIntLongMap? = null
        private set
    internal val anyWatched: DynamicBits? = if (recipientCount > Long.SIZE_BITS) DynamicBits() else null
    private val wideWatches: Array<DynamicBits>? = if (recipientCount > Long.SIZE_BITS) {
        Array(recipientCount) { DynamicBits() }
    } else {
        null
    }

    fun forRecipient(component: SearchComponent): BooleanWatchHandle {
        for (index in recipients.indices) {
            if (recipients[index] === component) return BooleanWatchHandle(this, index)
        }
        error("component is not an indexed assertion recipient")
    }

    fun watch(recipient: Int, variable: Int) {
        require(recipient in 0 until recipientCount) { "recipient index $recipient out of range 0..<$recipientCount" }
        require(variable >= 0) { "Boolean variable $variable must be non-negative" }
        when {
            usesByteMasks -> watchByte(recipient, variable)
            usesLongMasks -> watchLong(recipient, variable)
            else -> {
                checkNotNull(anyWatched).set(variable)
                checkNotNull(wideWatches)[recipient].set(variable)
            }
        }
    }

    internal fun byteMaskOf(variable: Int): Int {
        val masks = byteMasks
        if (variable in masks.indices) return masks[variable].toInt() and BYTE_WATCH_MASK
        val sparse = sparseMasks ?: return 0
        return sparse.getOrDefault(variable, 0L).toInt() and BYTE_WATCH_MASK
    }

    internal fun longMaskOf(variable: Int): Long {
        val masks = longMasks
        if (variable in masks.indices) return masks[variable]
        return sparseMasks?.getOrDefault(variable, 0L) ?: 0L
    }

    internal fun isWatchedWide(variable: Int): Boolean {
        val any = checkNotNull(anyWatched)
        return variable in 0 until any.size && any[variable]
    }

    internal fun isWatchedByWide(recipient: Int, variable: Int): Boolean {
        val bits = checkNotNull(wideWatches)[recipient]
        return variable in 0 until bits.size && bits[variable]
    }

    internal fun isWatchedByAnyOtherWide(variable: Int, excludedRecipient: Int): Boolean {
        if (!isWatchedWide(variable)) return false
        val watches = checkNotNull(wideWatches)
        for (index in watches.indices) {
            if (index != excludedRecipient) {
                val bits = watches[index]
                if (variable < bits.size && bits[variable]) return true
            }
        }
        return false
    }

    private fun watchByte(recipient: Int, variable: Int) {
        val bit = 1 shl recipient
        if (variable < TRAIL_DENSE_BOOL_LIMIT) {
            if (variable >= byteMasks.size) {
                byteMasks = byteMasks.copyOf(nextDenseCapacity(byteMasks.size, variable + 1))
            }
            byteMasks[variable] = (byteMasks[variable].toInt() or bit).toByte()
            return
        }
        val sparse = sparseMasks ?: MutableIntLongMap().also { sparseMasks = it }
        sparse.put(variable, sparse.getOrDefault(variable, 0L) or bit.toLong())
    }

    private fun watchLong(recipient: Int, variable: Int) {
        val bit = 1L shl recipient
        if (variable < TRAIL_DENSE_BOOL_LIMIT) {
            if (variable >= longMasks.size) {
                longMasks = longMasks.copyOf(nextDenseCapacity(longMasks.size, variable + 1))
            }
            longMasks[variable] = longMasks[variable] or bit
            return
        }
        val sparse = sparseMasks ?: MutableIntLongMap().also { sparseMasks = it }
        sparse.put(variable, sparse.getOrDefault(variable, 0L) or bit)
    }

    private fun nextDenseCapacity(current: Int, required: Int): Int {
        val grown = current + (current ushr 1) + DYNAMIC_BOOL_GROWTH_SLACK
        return maxOf(required, grown).coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
    }

    internal companion object {
        const val BYTE_WATCH_MASK = 0xFF
        val EMPTY_BYTE_ARRAY = ByteArray(0)
        val EMPTY_LONG_ARRAY = LongArray(0)
    }
}
