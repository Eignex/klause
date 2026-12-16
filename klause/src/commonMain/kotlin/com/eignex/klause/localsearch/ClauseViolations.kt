package com.eignex.klause.localsearch

import com.eignex.util.collections.Bits

internal class ClauseViolations(private val capacity: Int) {
    private val bits = Bits(capacity)

    // Block prefix counts give uniform sampling by rank without a dense id list or inverse map.
    private val blockCounts = IntArray(1 + ((capacity.toLong() + BLOCK_SIZE - 1) / BLOCK_SIZE).toInt())
    private val topBlockStep = blockCounts.lastIndex.takeHighestOneBit()

    var size: Int = 0
        private set

    fun contains(id: Int): Boolean = id in 0 until capacity && bits[id]

    fun update(id: Int, violated: Boolean) {
        if (bits[id] == violated) return
        val change = if (violated) {
            bits.set(id)
            1
        } else {
            bits.clear(id)
            -1
        }
        size += change
        var block = id / BLOCK_SIZE + 1
        while (block < blockCounts.size) {
            blockCounts[block] += change
            block += block.takeLowestOneBit()
        }
    }

    fun clear() {
        bits.clear()
        blockCounts.fill(0)
        size = 0
    }

    fun atRank(rank: Int): Int {
        require(rank in 0 until size)
        var index = rank
        var block = 0
        var step = topBlockStep
        while (step > 0) {
            val next = block + step
            if (next < blockCounts.size && blockCounts[next] <= index) {
                index -= blockCounts[next]
                block = next
            }
            step = step ushr 1
        }
        val from = block * BLOCK_SIZE
        val end = from + minOf(BLOCK_SIZE, capacity - from)
        for (id in from until end) {
            if (!bits[id]) continue
            if (index == 0) return id
            index--
        }
        error("Violation rank is outside the set")
    }

    inline fun forEach(action: (Int) -> Unit) {
        if (size > 0) bits.forEachSet(action)
    }
}

private const val BLOCK_SIZE = 128
