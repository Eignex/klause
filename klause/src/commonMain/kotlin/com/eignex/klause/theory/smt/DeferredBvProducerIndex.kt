package com.eignex.klause.theory.smt

import com.eignex.util.collections.BlockedIntSpanMap
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap

// Compact O(1) index from deferred bit-vector result variables to their producing entry and bit.
internal class DeferredBvProducerIndex {
    private val entryByVar = BlockedIntSpanMap()
    private var nonContiguousBitMaps: MutableIntObjectMap<MutableIntIntMap>? = null
    val hasOverwrites: Boolean get() = entryByVar.hasOverwrites

    fun record(entryIndex: Int, result: IntArray, resultBaseVar: Int) {
        if (result.isEmpty()) return
        if (resultBaseVar >= 0) {
            entryByVar.putRange(resultBaseVar, result.size, entryIndex)
        } else {
            recordSparse(entryIndex, result)
        }
    }

    fun entryOf(variable: Int): Int = entryByVar[variable]

    fun bitOf(entryIndex: Int, resultBaseVar: Int, variable: Int): Int =
        if (resultBaseVar >= 0) variable - resultBaseVar else sparseBitOf(entryIndex, variable)

    private fun sparseBitOf(entryIndex: Int, variable: Int): Int =
        nonContiguousBitMaps?.get(entryIndex)?.getOrDefault(variable, -1) ?: -1

    private fun recordSparse(entryIndex: Int, result: IntArray) {
        var minVar = Int.MAX_VALUE
        var maxVar = -1
        for (lit in result) {
            val v = lit ushr 1
            if (v < minVar) minVar = v
            if (v > maxVar) maxVar = v
        }
        entryByVar.reserveRange(minVar, maxVar)
        val maps = nonContiguousBitMaps
            ?: MutableIntObjectMap<MutableIntIntMap>().also { nonContiguousBitMaps = it }
        val bitMap = MutableIntIntMap(result.size)
        maps.put(entryIndex, bitMap)
        for (i in result.indices) {
            val v = result[i] ushr 1
            bitMap.put(v, i)
            entryByVar.put(v, entryIndex)
        }
    }

    companion object {
        fun contiguousBaseVar(result: IntArray): Int {
            if (result.isEmpty()) return -1
            val base = result[0] ushr 1
            if (result.size - 1 > Int.MAX_VALUE - base) return -1
            for (i in 1 until result.size) {
                if ((result[i] ushr 1) != base + i) return -1
            }
            return base
        }
    }
}
