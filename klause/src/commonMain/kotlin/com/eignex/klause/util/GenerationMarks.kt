package com.eignex.klause.util

// A set of small ids emptied in constant time: an id is marked while its stamp is the current generation.
internal class GenerationMarks(size: Int) {
    private var stamps = IntArray(size)
    internal var generation = 1

    fun ensureCapacity(size: Int) {
        if (stamps.size < size) stamps = stamps.copyOf(maxOf(size, stamps.size * 2))
    }

    fun clear() {
        if (generation == Int.MAX_VALUE) {
            stamps.fill(0)
            generation = 0
        }
        generation++
    }

    operator fun contains(id: Int): Boolean = stamps[id] == generation

    fun add(id: Int): Boolean {
        if (id in this) return false
        stamps[id] = generation
        return true
    }

    fun remove(id: Int) {
        stamps[id] = 0
    }
}
