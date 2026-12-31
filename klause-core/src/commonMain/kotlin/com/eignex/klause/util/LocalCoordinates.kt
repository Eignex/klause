package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Numbers source coordinates densely in the order they are first asked for.
@InternalKlauseApi
class LocalCoordinates {
    private val ids = MutableIntIntMap()
    val coordinates = IntArrayList()

    fun local(coordinate: Int): Int {
        val existing = ids.getOrDefault(coordinate, -1)
        if (existing >= 0) return existing
        val id = coordinates.size
        coordinates.add(coordinate)
        ids.put(coordinate, id)
        return id
    }

    fun clear() {
        ids.clear()
        coordinates.clear()
    }

    fun all(sources: List<Int>): IntArray = IntArray(sources.size) { local(sources[it]) }
}
