package com.eignex.klause.presolve.linear

import com.eignex.klause.presolve.SharedIntOccurrence
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

internal class AffineOccurrenceIndex(
    nVars: Int,
    private val seed: SharedIntOccurrence? = null,
) {
    private val lists = arrayOfNulls<IntArrayList>(nVars)
    private val positions = arrayOfNulls<Positions>(nVars)
    private val empty = IntArrayList(0)
    private val capacity = if (seed == null) null else IntArray(nVars)

    fun size(column: Int): Int = lists[column]?.size ?: seed?.count(column) ?: 0

    fun get(column: Int, k: Int): Int =
        lists[column]?.get(k) ?: checkNotNull(seed).flat[seed.offsets[column] + k]

    operator fun get(column: Int): IntIndexedCollection =
        lists[column] ?: if (seed == null) empty else SeedColumn(seed, column)

    fun add(column: Int, id: Int) {
        val list = writable(column)
        list.add(id)
        val index = positions[column]
        if (index != null) index.add(id, list.size - 1)
        else if (list.size > LINEAR_SCAN_LIMIT) {
            positions[column] = Positions(list.size).also { indexed ->
                for (slot in 0 until list.size) indexed.add(list[slot], slot)
            }
        }
    }

    fun remove(column: Int, id: Int) {
        if (size(column) == 0) return
        val list = writable(column)
        val index = positions[column]
        if (index == null) list.removeValueSwap(id) else index.removeSwap(list, id)
    }

    fun clear(column: Int) {
        val list = lists[column]
        if (list != null) list.clear() else lists[column] = IntArrayList(0)
        positions[column] = null
    }

    fun prepare(column: Int, scan: ScanMeter, extra: Int = 0): Boolean {
        if (capacity == null) return true
        val count = size(column)
        val needed = count.toLong() + extra
        if (needed <= capacity[column] && (needed <= LINEAR_SCAN_LIMIT || positions[column] != null)) return true
        val nextCapacity = maxOf(needed, 2L * capacity[column]).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        if (!scan.visit(nextCapacity.toLong())) return false
        val list = IntArrayList(nextCapacity)
        for (slot in 0 until count) {
            if (!scan.visit(1L)) return false
            list.add(get(column, slot))
        }
        if (nextCapacity > LINEAR_SCAN_LIMIT) {
            if (!scan.visit(nextCapacity.toLong() + nextCapacity / 2L)) return false
            val indexed = Positions(nextCapacity, nextCapacity / 2)
            for (slot in 0 until count) {
                if (!scan.visit(1L)) return false
                indexed.add(list[slot], slot)
            }
            positions[column] = indexed
        }
        lists[column] = list
        capacity[column] = nextCapacity
        return true
    }

    private fun writable(column: Int): IntArrayList {
        lists[column]?.let { return it }
        check(seed == null || seed.count(column) == 0) { "the affine edit must prepare borrowed readers" }
        return IntArrayList(0).also { lists[column] = it }
    }

    private class SeedColumn(private val seed: SharedIntOccurrence, column: Int) : IntIndexedCollection {
        private val offset = seed.offsets[column]
        override val size: Int = seed.count(column)
        override fun get(index: Int): Int = seed.flat[offset + index]
    }

    private class Positions(capacity: Int, repeatedCapacity: Int? = null) {
        private val single = MutableIntIntMap(capacity)
        private var repeated = repeatedCapacity?.let { MutableIntObjectMap<RepeatedPositions>(it) }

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
