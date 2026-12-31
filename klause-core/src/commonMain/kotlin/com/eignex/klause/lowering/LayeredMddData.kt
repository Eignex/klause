package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.table.Mdd
import com.eignex.util.collections.LongArrayList

// The sequence-independent structure of a plain `Mdd`, shared by a group of identical diagrams. Transitions
// are `(srcLocal, symbol, dstLocal)` records grouped by layer.
@InternalKlauseApi
class LayeredMddData(
    val numStatesPerLayer: IntArray,
    val layerStarts: IntArray,
    val transitions: LongArray,
    val initial: Int,
    val accepting: IntArray,
    val symbolHi: LongArray? = null,
) {
    val nLayers: Int get() = numStatesPerLayer.size - 1

    fun toMdd(seq: IntArray): Mdd = Mdd(
        seq = seq,
        numStatesPerLayer = numStatesPerLayer,
        layerStarts = layerStarts,
        transitions = transitions,
        initial = initial,
        accepting = accepting,
        recordStride = 3,
        symbolHi = symbolHi,
    )
}

// Each format supplies the layers. Nodes keep source order within a layer and the first root is initial.
// Every final-layer node accepts, with FlatZinc folding all such nodes onto its single terminal.
@InternalKlauseApi
class LayeredMddBuilder(
    private val nLayers: Int,
    private val layers: IntArray,
    singleTerminal: Boolean = false,
    intervals: Boolean = false,
) {
    private val counts = IntArray(nLayers + 1)
    private val local = IntArray(layers.size)
    private val records = Array(nLayers) { LongArrayList() }
    private val upper = if (intervals) Array(nLayers) { LongArrayList() } else null
    private var anyInterval = false

    init {
        if (singleTerminal) counts[nLayers] = 1
        for (node in layers.indices) {
            val layer = layers[node]
            if (layer in 0 until nLayers || (layer == nLayers && !singleTerminal)) local[node] = counts[layer]++
        }
    }

    fun add(src: Int, lo: Long, dst: Int, hi: Long = lo) {
        val layer = layers[src]
        val row = records[layer]
        row.add(local[src].toLong())
        row.add(lo)
        row.add(local[dst].toLong())
        upper?.get(layer)?.add(hi)
        if (hi > lo) {
            check(upper != null)
            anyInterval = true
        }
    }

    fun build(): LayeredMddData {
        val starts = IntArray(nLayers + 1)
        for (i in records.indices) starts[i + 1] = starts[i] + records[i].size
        val transitions = LongArray(starts.last())
        val symbolHi = if (anyInterval) LongArray(transitions.size / 3) else null
        for (i in records.indices) {
            var next = starts[i]
            records[i].forEach { transitions[next++] = it }
            if (symbolHi != null) {
                next = starts[i] / 3
                requireNotNull(upper)[i].forEach { symbolHi[next++] = it }
            }
        }
        return LayeredMddData(counts, starts, transitions, 0, IntArray(counts.last()) { it }, symbolHi)
    }
}
