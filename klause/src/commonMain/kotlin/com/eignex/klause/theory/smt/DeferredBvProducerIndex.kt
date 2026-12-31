package com.eignex.klause.theory.smt

import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap

// Compact O(1) index from deferred bit-vector result variables to their producing entry and bit.
// Each 32-variable block packs up to two contiguous producer segments into one Long (0L = empty),
// avoiding sentinel fills and leading-gap storage, and spills denser blocks to exact 32-slot pages.
internal class DeferredBvProducerIndex {
    private var blockBase = 0
    private var blocks = EMPTY_LONG_ARRAY
    private var overflowPages: ArrayList<IntArray>? = null
    private var nonContiguousBitMaps: MutableIntObjectMap<MutableIntIntMap>? = null
    var hasOverwrites: Boolean = false
        private set

    fun record(entryIndex: Int, result: IntArray, resultBaseVar: Int) {
        if (result.isEmpty()) return
        if (resultBaseVar >= 0) {
            recordContiguous(entryIndex, resultBaseVar, result.size)
        } else {
            recordSparse(entryIndex, result)
        }
    }

    fun entryOf(variable: Int): Int {
        val current = blocks
        val relBlock = (variable shr BLOCK_SHIFT) - blockBase
        if (relBlock !in current.indices) return -1
        val packed = current[relBlock]
        if (packed < 0L) return overflowEntry(packed, variable)
        val split = (packed ushr SPLIT_SHIFT).toInt()
        val mask = ((variable and BLOCK_MASK) - split) shr SIGN_SHIFT
        val a = (packed ushr ENTRY_A_SHIFT).toInt()
        val b = packed.toInt()
        return ((((a xor b) and mask) xor b) and ENTRY_MASK) - 1
    }

    fun bitOf(entryIndex: Int, resultBaseVar: Int, variable: Int): Int =
        if (resultBaseVar >= 0) variable - resultBaseVar else sparseBitOf(entryIndex, variable)

    private fun overflowEntry(packed: Long, variable: Int): Int =
        checkNotNull(overflowPages)[packed.toInt()][variable and BLOCK_MASK]

    private fun sparseBitOf(entryIndex: Int, variable: Int): Int =
        nonContiguousBitMaps?.get(entryIndex)?.getOrDefault(variable, -1) ?: -1

    private fun recordContiguous(entryIndex: Int, baseVar: Int, width: Int) {
        val lastVar = baseVar + width - 1
        ensureBlocks(baseVar shr BLOCK_SHIFT, lastVar shr BLOCK_SHIFT)
        var cur = baseVar
        while (true) {
            val block = cur shr BLOCK_SHIFT
            val lo = cur and BLOCK_MASK
            val blockLast = (block shl BLOCK_SHIFT) or BLOCK_MASK
            val hi = if (lastVar <= blockLast) (lastVar and BLOCK_MASK) + 1 else BLOCK_SIZE
            writeBlockSpan(block - blockBase, lo, hi, entryIndex)
            if (lastVar <= blockLast) break
            cur = blockLast + 1
        }
    }

    private fun recordSparse(entryIndex: Int, result: IntArray) {
        var minVar = Int.MAX_VALUE
        var maxVar = -1
        for (lit in result) {
            val v = lit ushr 1
            if (v < minVar) minVar = v
            if (v > maxVar) maxVar = v
        }
        ensureBlocks(minVar shr BLOCK_SHIFT, maxVar shr BLOCK_SHIFT)
        val maps = nonContiguousBitMaps
            ?: MutableIntObjectMap<MutableIntIntMap>().also { nonContiguousBitMaps = it }
        val bitMap = MutableIntIntMap(result.size)
        maps.put(entryIndex, bitMap)
        for (i in result.indices) {
            val v = result[i] ushr 1
            bitMap.put(v, i)
            val offset = v and BLOCK_MASK
            writeBlockSpan((v shr BLOCK_SHIFT) - blockBase, offset, offset + 1, entryIndex)
        }
    }

    private fun ensureBlocks(minBlock: Int, maxBlock: Int) {
        val current = blocks
        if (current.isEmpty()) {
            blockBase = minBlock
            blocks = LongArray(maxBlock - minBlock + 1)
            return
        }
        val oldBase = blockBase
        val oldSize = current.size
        if (minBlock >= oldBase && maxBlock < oldBase + oldSize) return
        val newBase = minOf(oldBase, minBlock)
        val newEnd = maxOf(oldBase + oldSize, maxBlock + 1)
        val needed = newEnd - newBase
        val doubled = if (oldSize > MAX_BLOCK_COUNT / 2) MAX_BLOCK_COUNT else oldSize * 2
        val newSize = minOf(MAX_BLOCK_COUNT, maxOf(needed, doubled))
        if (newBase == oldBase) {
            blocks = current.copyOf(newSize)
        } else {
            val grown = LongArray(newSize)
            current.copyInto(grown, destinationOffset = oldBase - newBase)
            blocks = grown
            blockBase = newBase
        }
    }

    private fun writeBlockSpan(relBlock: Int, lo: Int, hi: Int, entryIndex: Int) {
        val packed = blocks[relBlock]
        if (packed < 0L) {
            val page = checkNotNull(overflowPages)[packed.toInt()]
            if (!hasOverwrites && pageHasOtherEntry(page, lo, hi, entryIndex)) hasOverwrites = true
            page.fill(entryIndex, lo, hi)
            return
        }
        val encoded = entryIndex + 1
        if (!hasOverwrites && packed != 0L && packedHasOtherEntry(packed, lo, hi, encoded)) {
            hasOverwrites = true
        }
        if (encoded > ENTRY_MASK) {
            spillBlock(relBlock, packed, lo, hi, entryIndex)
            return
        }
        if (lo == 0 && hi == BLOCK_SIZE) {
            blocks[relBlock] = encoded.toLong()
            return
        }
        val updated = mergeBlock(packed, lo, hi, encoded)
        if (updated >= 0L) {
            blocks[relBlock] = updated
        } else {
            spillBlock(relBlock, packed, lo, hi, entryIndex)
        }
    }

    private fun pageHasOtherEntry(page: IntArray, lo: Int, hi: Int, entryIndex: Int): Boolean {
        for (i in lo until hi) {
            val existing = page[i]
            if (existing >= 0 && existing != entryIndex) return true
        }
        return false
    }

    private fun packedHasOtherEntry(packed: Long, lo: Int, hi: Int, encoded: Int): Boolean {
        val split = (packed ushr SPLIT_SHIFT).toInt()
        val a = (packed ushr ENTRY_A_SHIFT).toInt() and ENTRY_MASK
        val b = packed.toInt() and ENTRY_MASK
        return (lo < split && a != 0 && a != encoded) || (hi > split && b != 0 && b != encoded)
    }

    private fun mergeBlock(packed: Long, lo: Int, hi: Int, encoded: Int): Long {
        val split = (packed ushr SPLIT_SHIFT).toInt()
        val b = packed.toInt() and ENTRY_MASK
        if (split == 0) {
            return when {
                encoded == b -> packed
                lo == 0 -> packBlock(hi, encoded, b)
                hi == BLOCK_SIZE -> packBlock(lo, b, encoded)
                else -> -1L
            }
        }
        val a = (packed ushr ENTRY_A_SHIFT).toInt() and ENTRY_MASK
        return when {
            lo == 0 && hi >= split -> if (encoded == b) b.toLong() else packBlock(hi, encoded, b)
            hi == BLOCK_SIZE && lo <= split -> if (encoded == a) a.toLong() else packBlock(lo, a, encoded)
            hi <= split && encoded == a -> packed
            lo >= split && encoded == b -> packed
            else -> -1L
        }
    }

    private fun spillBlock(relBlock: Int, packed: Long, lo: Int, hi: Int, entryIndex: Int) {
        val split = (packed ushr SPLIT_SHIFT).toInt()
        val a = ((packed ushr ENTRY_A_SHIFT).toInt() and ENTRY_MASK) - 1
        val b = (packed.toInt() and ENTRY_MASK) - 1
        val page = IntArray(BLOCK_SIZE)
        if (split > 0) page.fill(a, 0, split)
        page.fill(b, split, BLOCK_SIZE)
        page.fill(entryIndex, lo, hi)
        val pages = overflowPages ?: ArrayList<IntArray>().also { overflowPages = it }
        val pageIndex = pages.size
        pages.add(page)
        blocks[relBlock] = OVERFLOW_FLAG or pageIndex.toLong()
    }

    companion object {
        private val EMPTY_LONG_ARRAY = LongArray(0)

        // Structural layout of one 64-bit block entry covering 32 variables:
        // bit 63: overflow flag, bits 58..62: 5-bit split, bits 29..57: left entry, bits 0..28: right entry.
        private const val BLOCK_SHIFT = 5
        private const val BLOCK_SIZE = 1 shl BLOCK_SHIFT
        private const val BLOCK_MASK = BLOCK_SIZE - 1
        private const val ENTRY_BITS = 29
        private const val ENTRY_MASK = (1 shl ENTRY_BITS) - 1
        private const val ENTRY_A_SHIFT = ENTRY_BITS
        private const val SPLIT_SHIFT = ENTRY_BITS * 2
        private const val OVERFLOW_FLAG = Long.MIN_VALUE
        private const val SIGN_SHIFT = Int.SIZE_BITS - 1
        private const val MAX_BLOCK_COUNT = (Int.MAX_VALUE ushr BLOCK_SHIFT) + 1

        fun contiguousBaseVar(result: IntArray): Int {
            if (result.isEmpty()) return -1
            val base = result[0] ushr 1
            if (result.size - 1 > Int.MAX_VALUE - base) return -1
            for (i in 1 until result.size) {
                if ((result[i] ushr 1) != base + i) return -1
            }
            return base
        }

        private fun packBlock(split: Int, a: Int, b: Int): Long =
            (split.toLong() shl SPLIT_SHIFT) or
                (a.toLong() shl ENTRY_A_SHIFT) or
                b.toLong()
    }
}
