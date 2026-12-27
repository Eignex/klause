package com.eignex.klause.backtrack

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongIntMap

internal const val PARITY_CUBE_SLOT_BYTES: Long = 13L
internal const val PARITY_WIDE_SLOT_BYTES: Long = 40L
internal const val PARITY_PAIR_QUEUE_ENTRY_BYTES: Long = 20L
internal const val PARITY_EMPTY_COL: Int = -1
internal const val PARITY_BINARY_SENTINEL: Int = -2

private const val BINARY_EVEN_MASK = 0x9
private const val BINARY_ODD_MASK = 0x6
private const val TERNARY_EVEN_MASK = 0x69
private const val TERNARY_ODD_MASK = 0x96

// Thue-Morse parity bitmasks for 4-, 5-, and 6-variable XOR cubes: bit m is set iff m has even (resp. odd) popcount.
private const val WIDTH4_EVEN_MASK = 0x9669L
private const val WIDTH4_ODD_MASK = 0x6996L
private const val WIDTH5_EVEN_MASK = 0x6996_9669L
private const val WIDTH5_ODD_MASK = 0x9669_6996L
private const val WIDTH6_EVEN_MASK = -0x6996_9669_9669_6997L // 0x9669_6996_6996_9669uL
private const val WIDTH6_ODD_MASK = 0x6996_9669_9669_6996L

internal fun parityHighestPowerOfTwo(value: Int): Int =
    if (value <= 0) 0 else 1 shl (Int.SIZE_BITS - 1 - value.countLeadingZeroBits())

internal fun parityRecordSortedLiterals(
    sortedLits: IntArray,
    width: Int,
    colsScratch: IntArray,
    binaryTernary: ParityCubeTable,
    wide: WideParityCubeTable?,
    budget: InprocessingBudget,
): Boolean {
    if (width < 2) return true
    if (width == 2) {
        val a = sortedLits[0]
        val b = sortedLits[1]
        val c0 = Lit.variable(a)
        val c1 = Lit.variable(b)
        if (c0 == c1) return true
        val forbidden = (if (Lit.isPositive(a)) 0 else 1) or (if (Lit.isPositive(b)) 0 else 2)
        return binaryTernary.record(c0, c1, PARITY_BINARY_SENTINEL, forbidden, budget)
    }
    if (width == 3) {
        val a = sortedLits[0]
        val b = sortedLits[1]
        val c = sortedLits[2]
        val c0 = Lit.variable(a)
        val c1 = Lit.variable(b)
        val c2 = Lit.variable(c)
        if (c0 == c1 || c1 == c2) return true
        val forbidden = (if (Lit.isPositive(a)) 0 else 1) or
            (if (Lit.isPositive(b)) 0 else 2) or
            (if (Lit.isPositive(c)) 0 else 4)
        return binaryTernary.record(c0, c1, c2, forbidden, budget)
    }
    if (wide == null || width > PARITY_MAX_CUBE_WIDTH) return true
    var forbidden = 0
    for (i in 0 until width) {
        val lit = sortedLits[i]
        val col = Lit.variable(lit)
        if (i > 0 && col == colsScratch[i - 1]) return true
        colsScratch[i] = col
        if (!Lit.isPositive(lit)) forbidden = forbidden or (1 shl i)
    }
    return wide.record(colsScratch, width, forbidden, budget)
}

internal class ParityCubeTable(initialCapacity: Int, private val maxCapacity: Int) {
    var capacity: Int = initialCapacity
        private set
    var col0: IntArray = IntArray(initialCapacity) { PARITY_EMPTY_COL }
        private set
    var col1: IntArray = IntArray(initialCapacity)
        private set
    var col2: IntArray = IntArray(initialCapacity)
        private set
    var masks: ByteArray = ByteArray(initialCapacity)
        private set
    private var size = 0
    var hasCompleteCube: Boolean = false
        private set

    fun record(c0: Int, c1: Int, c2: Int, forbidden: Int, budget: InprocessingBudget): Boolean {
        if (size * 2 >= capacity && capacity < maxCapacity) {
            if (!grow(budget)) return false
        }
        val mask = capacity - 1
        var slot = hash(c0, c1, c2) and mask
        var probes = 0
        while (true) {
            if (!budget.visit(1)) return false
            val existing0 = col0[slot]
            if (existing0 == PARITY_EMPTY_COL) {
                if (size * 2 >= capacity) return true
                col0[slot] = c0
                col1[slot] = c1
                col2[slot] = c2
                masks[slot] = (1 shl forbidden).toByte()
                size++
                return true
            }
            if (existing0 == c0 && col1[slot] == c1 && col2[slot] == c2) {
                val updated = (masks[slot].toInt() and 0xFF) or (1 shl forbidden)
                masks[slot] = updated.toByte()
                if (!hasCompleteCube) {
                    val even = if (c2 == PARITY_BINARY_SENTINEL) BINARY_EVEN_MASK else TERNARY_EVEN_MASK
                    val odd = if (c2 == PARITY_BINARY_SENTINEL) BINARY_ODD_MASK else TERNARY_ODD_MASK
                    if ((updated and even) == even || (updated and odd) == odd) hasCompleteCube = true
                }
                return true
            }
            if (++probes >= capacity) return true
            slot = (slot + 1) and mask
        }
    }

    fun extractInto(builder: ExtractedRowsBuilder, budget: InprocessingBudget): Boolean {
        for (slot in 0 until capacity) {
            if (!budget.visit(1)) return false
            val c0 = col0[slot]
            if (c0 == PARITY_EMPTY_COL) continue
            val c1 = col1[slot]
            val c2 = col2[slot]
            val mask = masks[slot].toInt() and 0xFF
            val even = if (c2 == PARITY_BINARY_SENTINEL) BINARY_EVEN_MASK else TERNARY_EVEN_MASK
            val odd = if (c2 == PARITY_BINARY_SENTINEL) BINARY_ODD_MASK else TERNARY_ODD_MASK
            for (rhs in 1 downTo 0) {
                val forbidden = if (rhs == 1) even else odd
                if (mask and forbidden != forbidden) continue
                if (c2 == PARITY_BINARY_SENTINEL) builder.addRow2(c0, c1, rhs)
                else builder.addRow3(c0, c1, c2, rhs)
            }
        }
        return true
    }

    private fun grow(budget: InprocessingBudget): Boolean {
        val newCapacity = capacity * 2
        if (!budget.visit(capacity)) return false
        val old0 = col0
        val old1 = col1
        val old2 = col2
        val oldMasks = masks
        val new0 = IntArray(newCapacity) { PARITY_EMPTY_COL }
        val new1 = IntArray(newCapacity)
        val new2 = IntArray(newCapacity)
        val newMasks = ByteArray(newCapacity)
        val mask = newCapacity - 1
        for (i in old0.indices) {
            val c0 = old0[i]
            if (c0 == PARITY_EMPTY_COL) continue
            val c1 = old1[i]
            val c2 = old2[i]
            var slot = hash(c0, c1, c2) and mask
            while (new0[slot] != PARITY_EMPTY_COL) slot = (slot + 1) and mask
            new0[slot] = c0
            new1[slot] = c1
            new2[slot] = c2
            newMasks[slot] = oldMasks[i]
        }
        col0 = new0
        col1 = new1
        col2 = new2
        masks = newMasks
        capacity = newCapacity
        return true
    }

    private fun hash(c0: Int, c1: Int, c2: Int): Int {
        var h = c0 * -1640531527
        h = (h xor (c1 * -2048144777))
        h = (h xor (c2 * -1028477379))
        return h xor (h ushr 16)
    }
}

// Open-addressed truth-table cube accumulator for 4..6-column XOR cubes; each slot stores all 2^width forbidden
// assignment bits in a single 64-bit Long word.
internal class WideParityCubeTable(initialCapacity: Int, private val maxCapacity: Int) {
    private var capacity: Int = initialCapacity
    private var offsets: IntArray = IntArray(initialCapacity) { PARITY_EMPTY_COL }
    private var widths: ByteArray = ByteArray(initialCapacity)
    private var hashes: IntArray = IntArray(initialCapacity)
    private var masks: LongArray = LongArray(initialCapacity)
    private var colPool: IntArray = IntArray(initialCapacity * 4)
    private var poolSize: Int = 0
    private val maxPoolInts: Int = minOf(Int.MAX_VALUE / 2, maxCapacity * PARITY_MAX_CUBE_WIDTH)
    private var size: Int = 0
    var hasCompleteCube: Boolean = false
        private set

    fun record(cols: IntArray, width: Int, forbidden: Int, budget: InprocessingBudget): Boolean {
        if (size * 2 >= capacity && capacity < maxCapacity) {
            if (!grow(budget)) return false
        }
        val h = hashCols(cols, width)
        val mask = capacity - 1
        var slot = h and mask
        var probes = 0
        while (true) {
            if (!budget.visit(1)) return false
            val existingOffset = offsets[slot]
            if (existingOffset == PARITY_EMPTY_COL) {
                if (size * 2 >= capacity || poolSize + width > maxPoolInts) return true
                if (poolSize + width > colPool.size) {
                    if (!growPool(poolSize + width, budget)) return false
                }
                val start = poolSize
                for (i in 0 until width) colPool[start + i] = cols[i]
                poolSize += width
                offsets[slot] = start
                widths[slot] = width.toByte()
                hashes[slot] = h
                masks[slot] = 1L shl forbidden
                size++
                return true
            }
            if (widths[slot].toInt() == width && hashes[slot] == h && matchesPool(existingOffset, cols, width)) {
                val updated = masks[slot] or (1L shl forbidden)
                masks[slot] = updated
                if (!hasCompleteCube) {
                    val even = wideEvenMask(width)
                    val odd = wideOddMask(width)
                    if ((updated and even) == even || (updated and odd) == odd) hasCompleteCube = true
                }
                return true
            }
            if (++probes >= capacity) return true
            slot = (slot + 1) and mask
        }
    }

    fun extractInto(builder: ExtractedRowsBuilder, budget: InprocessingBudget): Boolean {
        for (slot in 0 until capacity) {
            if (!budget.visit(1)) return false
            val offset = offsets[slot]
            if (offset == PARITY_EMPTY_COL) continue
            val width = widths[slot].toInt()
            val mask = masks[slot]
            val even = wideEvenMask(width)
            val odd = wideOddMask(width)
            for (rhs in 1 downTo 0) {
                val forbidden = if (rhs == 1) even else odd
                if ((mask and forbidden) != forbidden) continue
                builder.addRowSlice(colPool, offset, width, rhs)
            }
        }
        return true
    }

    private fun matchesPool(offset: Int, cols: IntArray, width: Int): Boolean {
        for (i in 0 until width) {
            if (colPool[offset + i] != cols[i]) return false
        }
        return true
    }

    private fun growPool(required: Int, budget: InprocessingBudget): Boolean {
        val next = minOf(maxPoolInts, maxOf(required, colPool.size * 2))
        if (!budget.visit(colPool.size)) return false
        colPool = colPool.copyOf(next)
        return true
    }

    private fun grow(budget: InprocessingBudget): Boolean {
        val newCapacity = capacity * 2
        if (!budget.visit(capacity)) return false
        val oldOffsets = offsets
        val oldWidths = widths
        val oldHashes = hashes
        val oldMasks = masks
        val newOffsets = IntArray(newCapacity) { PARITY_EMPTY_COL }
        val newWidths = ByteArray(newCapacity)
        val newHashes = IntArray(newCapacity)
        val newMasks = LongArray(newCapacity)
        val mask = newCapacity - 1
        for (i in oldOffsets.indices) {
            val offset = oldOffsets[i]
            if (offset == PARITY_EMPTY_COL) continue
            val h = oldHashes[i]
            var slot = h and mask
            while (newOffsets[slot] != PARITY_EMPTY_COL) slot = (slot + 1) and mask
            newOffsets[slot] = offset
            newWidths[slot] = oldWidths[i]
            newHashes[slot] = h
            newMasks[slot] = oldMasks[i]
        }
        offsets = newOffsets
        widths = newWidths
        hashes = newHashes
        masks = newMasks
        capacity = newCapacity
        return true
    }

    private fun hashCols(cols: IntArray, width: Int): Int {
        var h = width * -1640531527
        for (i in 0 until width) {
            h = (h * 31) xor (cols[i] * -2048144777)
        }
        return h xor (h ushr 16)
    }

    private fun wideEvenMask(width: Int): Long = when (width) {
        4 -> WIDTH4_EVEN_MASK
        5 -> WIDTH5_EVEN_MASK
        6 -> WIDTH6_EVEN_MASK
        else -> error("Unsupported wide parity cube width: $width")
    }

    private fun wideOddMask(width: Int): Long = when (width) {
        4 -> WIDTH4_ODD_MASK
        5 -> WIDTH5_ODD_MASK
        6 -> WIDTH6_ODD_MASK
        else -> error("Unsupported wide parity cube width: $width")
    }
}

internal class ExtractedRows(
    val vars: IntArray,
    val offsets: IntArray,
    val rhs: IntArray,
    val numBoolVars: Int,
    val gateLit1: IntArray,
    val gateLit2: IntArray,
    val gateAlreadyBinaryZero: BooleanArray,
) {
    val count: Int get() = rhs.size
}

internal class ExtractedRowsBuilder(private val numBoolVars: Int) {
    private val vars = IntArrayList()
    private val offsets = IntArrayList().apply { add(0) }
    private val rhs = IntArrayList()
    private val gateLit1 = IntArrayList()
    private val gateLit2 = IntArrayList()
    private val gateByPair = MutableLongIntMap()
    private var gateBinaryZero = BooleanArray(16)
    private var gateSeenInRow = BooleanArray(16)

    fun registerGate(lit1: Int, lit2: Int): Int {
        val lo = minOf(lit1, lit2)
        val hi = maxOf(lit1, lit2)
        val key = (lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL)
        val existing = gateByPair.getOrDefault(key, -1)
        if (existing >= 0) return existing
        val index = gateLit1.size
        gateLit1.add(lo)
        gateLit2.add(hi)
        if (index >= gateBinaryZero.size) {
            val next = gateBinaryZero.size * 2
            gateBinaryZero = gateBinaryZero.copyOf(next)
            gateSeenInRow = gateSeenInRow.copyOf(next)
        }
        val col = numBoolVars + index
        gateByPair.put(key, col)
        return col
    }

    fun markGateAlreadyBinaryZero(gateCol: Int): Boolean {
        val index = gateCol - numBoolVars
        if (index !in gateBinaryZero.indices || gateBinaryZero[index]) return false
        gateBinaryZero[index] = true
        return true
    }

    fun hasGateRow(gateCol: Int): Boolean {
        val index = gateCol - numBoolVars
        return index in gateSeenInRow.indices && gateSeenInRow[index]
    }

    fun clearRows() {
        vars.clear()
        offsets.clear()
        offsets.add(0)
        rhs.clear()
        gateSeenInRow.fill(false, 0, gateLit1.size)
    }

    fun addRow1(c0: Int, targetParity: Int) {
        vars.add(c0)
        markGateSeen(c0)
        offsets.add(vars.size)
        rhs.add(targetParity)
    }

    fun addRow2(c0: Int, c1: Int, targetParity: Int) {
        vars.add(c0)
        vars.add(c1)
        markGateSeen(c0)
        markGateSeen(c1)
        offsets.add(vars.size)
        rhs.add(targetParity)
    }

    fun addRow3(c0: Int, c1: Int, c2: Int, targetParity: Int) {
        vars.add(c0)
        vars.add(c1)
        vars.add(c2)
        markGateSeen(c0)
        markGateSeen(c1)
        markGateSeen(c2)
        offsets.add(vars.size)
        rhs.add(targetParity)
    }

    fun addRowSlice(source: IntArray, start: Int, width: Int, targetParity: Int) {
        for (i in 0 until width) {
            val col = source[start + i]
            vars.add(col)
            markGateSeen(col)
        }
        offsets.add(vars.size)
        rhs.add(targetParity)
    }

    fun build(): ExtractedRows = ExtractedRows(
        vars = vars.toIntArray(),
        offsets = offsets.toIntArray(),
        rhs = rhs.toIntArray(),
        numBoolVars = numBoolVars,
        gateLit1 = gateLit1.toIntArray(),
        gateLit2 = gateLit2.toIntArray(),
        gateAlreadyBinaryZero = gateBinaryZero.copyOf(gateLit1.size),
    )

    private fun markGateSeen(col: Int) {
        if (col >= numBoolVars) {
            val index = col - numBoolVars
            if (index in gateSeenInRow.indices) gateSeenInRow[index] = true
        }
    }
}
