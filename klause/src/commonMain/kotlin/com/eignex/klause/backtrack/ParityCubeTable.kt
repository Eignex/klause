package com.eignex.klause.backtrack

import com.eignex.util.collections.IntArrayList

internal const val PARITY_CUBE_SLOT_BYTES: Long = 13L
private const val PARITY_EMPTY_COL: Int = -1
internal const val PARITY_BINARY_SENTINEL: Int = -2

private const val BINARY_EVEN_MASK = 0x9
private const val BINARY_ODD_MASK = 0x6
private const val TERNARY_EVEN_MASK = 0x69
private const val TERNARY_ODD_MASK = 0x96

// Collects the clauses over each pair and triple of variables. A slot holds one bit per forbidden assignment, so a
// complete parity equation shows as the full set of odd or even assignments.
internal class ParityCubeTable(initialCapacity: Int, private val maxCapacity: Int) {
    private var capacity = initialCapacity
    private var col0 = IntArray(initialCapacity) { PARITY_EMPTY_COL }
    private var col1 = IntArray(initialCapacity)
    private var col2 = IntArray(initialCapacity)
    private var masks = ByteArray(initialCapacity)
    private var size = 0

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
                masks[slot] = (masks[slot].toInt() or (1 shl forbidden)).toByte()
                return true
            }
            if (++probes >= capacity) return true
            slot = (slot + 1) and mask
        }
    }

    // Null when the budget runs out.
    fun extract(budget: InprocessingBudget): ParityRows? {
        val vars = IntArrayList()
        val offsets = IntArrayList().apply { add(0) }
        val rhs = IntArrayList()
        for (slot in 0 until capacity) {
            if (!budget.visit(1)) return null
            val c0 = col0[slot]
            if (c0 == PARITY_EMPTY_COL) continue
            val c2 = col2[slot]
            val mask = masks[slot].toInt() and 0xFF
            val even = if (c2 == PARITY_BINARY_SENTINEL) BINARY_EVEN_MASK else TERNARY_EVEN_MASK
            val odd = if (c2 == PARITY_BINARY_SENTINEL) BINARY_ODD_MASK else TERNARY_ODD_MASK
            for (parity in 1 downTo 0) {
                val forbidden = if (parity == 1) even else odd
                if (mask and forbidden != forbidden) continue
                vars.add(c0)
                vars.add(col1[slot])
                if (c2 != PARITY_BINARY_SENTINEL) vars.add(c2)
                offsets.add(vars.size)
                rhs.add(parity)
            }
        }
        return ParityRows(vars.toIntArray(), offsets.toIntArray(), rhs.toIntArray())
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

// Row `r` states that the variables between `offsets[r]` and `offsets[r + 1]` sum to `rhs[r]` modulo two.
internal class ParityRows(val vars: IntArray, val offsets: IntArray, val rhs: IntArray) {
    val count: Int get() = rhs.size
}
