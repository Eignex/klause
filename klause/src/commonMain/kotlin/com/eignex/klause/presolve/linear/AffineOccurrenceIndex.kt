package com.eignex.klause.presolve.linear

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

internal class AffineOccurrenceIndex(nVars: Int) {
    private val lists = Array(nVars) { IntArrayList(0) }
    private val positions = arrayOfNulls<Positions>(nVars)

    operator fun get(column: Int): IntIndexedCollection = lists[column]

    fun add(column: Int, id: Int) {
        val list = lists[column]
        list.add(id)
        val index = positions[column]
        if (index != null) index.add(id, list.size - 1)
        else if (list.size > LINEAR_SCAN_LIMIT) positions[column] = Positions(list)
    }

    fun remove(column: Int, id: Int) {
        val list = lists[column]
        val index = positions[column]
        if (index == null) list.removeValueSwap(id) else index.removeSwap(list, id)
    }

    fun clear(column: Int) {
        lists[column].clear()
        positions[column] = null
    }

    private class Positions(list: IntArrayList) {
        private val single = MutableIntIntMap(list.size)
        private var repeated: MutableIntObjectMap<RepeatedPositions>? = null

        init {
            for (slot in 0 until list.size) add(list[slot], slot)
        }

        fun add(id: Int, slot: Int) {
            val group = repeated?.get(id)
            if (group != null) {
                group.add(slot)
                return
            }
            val first = single.getOrDefault(id, -1)
            if (first < 0) {
                single.put(id, slot)
            } else {
                single.remove(id)
                val groups = repeated ?: MutableIntObjectMap<RepeatedPositions>().also { repeated = it }
                groups.put(id, RepeatedPositions(first).apply { add(slot) })
            }
        }

        fun removeSwap(list: IntArrayList, id: Int) {
            val group = repeated?.get(id)
            val slot = group?.first() ?: single.getOrDefault(id, -1)
            if (slot < 0) return
            val last = list.size - 1
            val moved = list[last]
            // Match first-occurrence removal even if a factor mentions the same column in several roles.
            if (moved == id) {
                forget(id, last, group)
            } else {
                forget(id, slot, group)
                val movedGroup = repeated?.get(moved)
                if (movedGroup == null) single.put(moved, slot)
                else {
                    movedGroup.remove(last)
                    movedGroup.add(slot)
                }
            }
            list.removeAtSwap(slot)
        }

        private fun forget(id: Int, slot: Int, group: RepeatedPositions?) {
            if (group == null) {
                single.remove(id)
            } else {
                group.remove(slot)
                if (group.size == 1) {
                    single.put(id, group.first())
                    repeated?.remove(id)
                }
            }
        }
    }

    // Each word marks the nonempty words below it. Finding the first position or changing a bit visits
    // at most seven levels, regardless of column degree or the number of times a factor occurs.
    private class RepeatedPositions(first: Int) {
        private val words = MutableLongIntMap(8)
        var size: Int = 0
            private set

        init {
            add(first)
        }

        fun add(slot: Int) {
            size++
            update(slot, add = true)
        }

        fun remove(slot: Int) {
            size--
            update(slot, add = false)
        }

        fun first(): Int {
            var word = 0
            for (level in TOP_LEVEL downTo 0) {
                val mask = words.getOrDefault(key(level, word), 0)
                word = (word shl WORD_SHIFT) or mask.countTrailingZeroBits()
            }
            return word
        }

        private fun update(slot: Int, add: Boolean) {
            var index = slot
            for (level in 0..TOP_LEVEL) {
                val bit = 1 shl (index and WORD_MASK)
                index = index ushr WORD_SHIFT
                val key = key(level, index)
                val before = words.getOrDefault(key, 0)
                val after = if (add) before or bit else before and bit.inv()
                if (after == 0) words.remove(key) else words.put(key, after)
                if ((before == 0) == (after == 0)) break
            }
        }

        private fun key(level: Int, word: Int): Long = (level.toLong() shl Int.SIZE_BITS) or word.toLong()
    }

    private companion object {
        const val LINEAR_SCAN_LIMIT = 32
        const val WORD_SHIFT = 5
        const val WORD_MASK = Int.SIZE_BITS - 1
        const val TOP_LEVEL = (Int.SIZE_BITS - 2) / WORD_SHIFT
    }
}
