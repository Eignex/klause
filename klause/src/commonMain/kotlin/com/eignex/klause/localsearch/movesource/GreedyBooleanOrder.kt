package com.eignex.klause.localsearch.movesource

// Draw a uniform rank among unused coordinates instead of keeping a shuffled Int per coordinate.
// A Fenwick tree counts removals by block. The all-unused initial state needs no prefill.
internal class GreedyBooleanOrder(private val size: Int) {
    private val visited = LongArray(blockCount(size, WORD_SHIFT))
    private val removed = IntArray(blockCount(size, BLOCK_SHIFT) + 1)

    var remaining: Int = size
        private set

    init {
        val tail = size and WORD_MASK
        if (tail != 0) visited[visited.lastIndex] = -1L shl tail
    }

    fun take(unvisitedRank: Int): Int {
        require(unvisitedRank in 0 until remaining)
        var rank = unvisitedRank
        var block = 0
        var step = removed.lastIndex.takeHighestOneBit()
        while (step != 0) {
            val end = block + step
            if (end < removed.size) {
                val available = blockEnd(end) - blockEnd(block) - removed[end]
                if (rank >= available) {
                    rank -= available
                    block = end
                }
            }
            step = step ushr 1
        }

        val wordEnd = minOf(visited.size, (block + 1) shl WORDS_PER_BLOCK_SHIFT)
        for (word in (block shl WORDS_PER_BLOCK_SHIFT) until wordEnd) {
            val free = visited[word].inv()
            val count = free.countOneBits()
            if (rank >= count) {
                rank -= count
                continue
            }
            val bit = bitAt(free, rank)
            visited[word] = visited[word] or (1L shl bit)
            remaining--
            var node = block + 1
            while (node < removed.size) {
                removed[node]++
                node += node and -node
            }
            return (word shl WORD_SHIFT) + bit
        }
        error("Unvisited rank must resolve in its block")
    }

    private fun blockEnd(block: Int): Int = minOf(size.toLong(), block.toLong() shl BLOCK_SHIFT).toInt()

    private companion object {
        const val WORD_SHIFT = 6
        const val WORD_MASK = (1 shl WORD_SHIFT) - 1
        const val WORDS_PER_BLOCK_SHIFT = 4
        const val BLOCK_SHIFT = WORD_SHIFT + WORDS_PER_BLOCK_SHIFT

        fun blockCount(size: Int, shift: Int): Int = ((size.toLong() + (1 shl shift) - 1) ushr shift).toInt()

        fun bitAt(word: Long, rank: Int): Int {
            var bits = word
            var wanted = rank
            var width = Long.SIZE_BITS / 2
            var offset = 0
            while (wanted != 0) {
                val lower = bits and (-1L ushr (Long.SIZE_BITS - width))
                val count = lower.countOneBits()
                if (wanted < count) {
                    bits = lower
                } else {
                    bits = bits ushr width
                    wanted -= count
                    offset += width
                }
                width /= 2
            }
            return offset + bits.countTrailingZeroBits()
        }
    }
}
