package com.eignex.util.collections

// Rank within a membership word locates the dense position among that word's active IDs.
internal class CompactIntSwapSet(val capacity: Int) {
    private val membership = LongArray(pageCount(capacity, GROUP_SHIFT))
    private val positions = arrayOfNulls<IntArray>(membership.size)
    private val members = arrayOfNulls<IntArray>(pageCount(capacity, MEMBER_SHIFT))

    var size: Int = 0
        private set

    val primitiveCapacityBytes: Long
        get() = membership.size.toLong() * Long.SIZE_BYTES +
            (members.sumOf { it?.size?.toLong() ?: 0L } + positions.sumOf { it?.size?.toLong() ?: 0L }) * Int.SIZE_BYTES

    fun contains(id: Int): Boolean = membership[id ushr GROUP_SHIFT] and mask(id) != 0L

    fun add(id: Int): Boolean {
        val group = id ushr GROUP_SHIFT
        val bit = mask(id)
        val word = membership[group]
        if (word and bit != 0L) return false

        val page = memberPageForAppend()
        val count = word.countOneBits()
        val entries = positionPageForInsert(group, count)
        val at = rank(word, bit)
        entries.copyInto(entries, destinationOffset = at + 1, startIndex = at, endIndex = count)
        entries[at] = size
        membership[group] = word or bit
        page[size and MEMBER_MASK] = id
        size++
        return true
    }

    private fun memberPageForAppend(): IntArray {
        val page = size ushr MEMBER_SHIFT
        return members[page] ?: IntArray(minOf(MEMBER_SIZE, capacity - size)).also { members[page] = it }
    }

    private fun positionPageForInsert(group: Int, used: Int): IntArray {
        val entries = positions[group]
        if (entries != null && used < entries.size) return entries
        val count = minOf(maxOf(4, used * 2), GROUP_SIZE, capacity - (group shl GROUP_SHIFT))
        return (entries?.copyOf(count) ?: IntArray(count)).also { positions[group] = it }
    }

    fun remove(id: Int): Boolean {
        val group = id ushr GROUP_SHIFT
        val bit = mask(id)
        val word = membership[group]
        if (word and bit == 0L) return false

        val entries = checkNotNull(positions[group])
        val at = rank(word, bit)
        val position = entries[at]
        val tail = size - 1
        if (position != tail) {
            val last = member(tail)
            checkNotNull(members[position ushr MEMBER_SHIFT])[position and MEMBER_MASK] = last
            setPosition(last, position)
        }

        val remaining = word xor bit
        membership[group] = remaining
        if (remaining == 0L) {
            positions[group] = null
        } else {
            entries.copyInto(entries, destinationOffset = at, startIndex = at + 1, endIndex = word.countOneBits())
        }
        size = tail
        // Keep one spare tail page for insertions around the page boundary.
        if (tail and MEMBER_MASK == 0 && tail ushr MEMBER_SHIFT < members.lastIndex) {
            members[(tail ushr MEMBER_SHIFT) + 1] = null
        }
        return true
    }

    private fun setPosition(id: Int, position: Int) {
        val group = id ushr GROUP_SHIFT
        checkNotNull(positions[group])[rank(membership[group], mask(id))] = position
    }

    operator fun get(index: Int): Int {
        if (index !in 0 until size) throw IndexOutOfBoundsException("Index $index outside set size $size")
        return member(index)
    }

    private fun member(index: Int): Int = checkNotNull(members[index ushr MEMBER_SHIFT])[index and MEMBER_MASK]

    fun toIntArray(): IntArray {
        val out = IntArray(size)
        for (from in 0 until size step MEMBER_SIZE) {
            checkNotNull(members[from ushr MEMBER_SHIFT]).copyInto(
                out, destinationOffset = from, endIndex = minOf(size - from, MEMBER_SIZE),
            )
        }
        return out
    }

    fun clear() {
        for (i in 0 until size) {
            val group = member(i) ushr GROUP_SHIFT
            membership[group] = 0L
            positions[group] = null
        }
        for (page in 0 until minOf(members.size, (size ushr MEMBER_SHIFT) + 2)) members[page] = null
        size = 0
    }

    private companion object {
        const val GROUP_SHIFT = 6
        const val GROUP_SIZE = 1 shl GROUP_SHIFT
        const val MEMBER_SHIFT = 12
        const val MEMBER_SIZE = 1 shl MEMBER_SHIFT
        const val MEMBER_MASK = MEMBER_SIZE - 1

        fun pageCount(capacity: Int, shift: Int): Int =
            ((capacity.toLong() + (1 shl shift) - 1) ushr shift).toInt()

        fun mask(id: Int): Long = 1L shl (id and (GROUP_SIZE - 1))

        fun rank(word: Long, bit: Long): Int = (word and (bit - 1L)).countOneBits()
    }
}
