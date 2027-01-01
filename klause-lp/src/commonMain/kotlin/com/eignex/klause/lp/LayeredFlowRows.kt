package com.eignex.klause.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The states reachable in each layer, and the number of arcs leaving them.
internal class LayeredReach(val states: Array<IntHashSet>, val arcCount: Long)

internal fun runLayeredReach(prepare: suspend SequenceScope<Unit>.() -> LayeredReach?): LayeredReach? {
    var result: LayeredReach? = null
    sequence<Unit> { result = prepare() }.forEach { }
    return result
}

internal suspend inline fun SequenceScope<Unit>.prepareLayeredHull(
    seq: IntArray,
    boxes: RootBoxes,
    endRows: Long,
    prepareReach: ((Int) -> IntDomain, Int) -> LayeredReach?,
): LpSizeEstimate? {
    if (!prepareStatesBothBounds(boxes.problem, seq)) return null
    val reach = prepareReach(boxes::domain, boxes.tuning.relaxation.hullExpandedMaxColumns) ?: return null
    return LpSizeEstimate(cols = reach.arcCount, rows = reach.arcCount + seq.size + endRows)
}

internal suspend fun SequenceScope<Unit>.emptyLayers(count: Int): Array<IntHashSet> {
    val pending = arrayOfNulls<IntHashSet>(count)
    yield(Unit)
    for (i in pending.indices) {
        pending[i] = IntHashSet()
        if ((i + 1) % 256 == 0) yield(Unit)
    }
    @Suppress("UNCHECKED_CAST")
    return pending as Array<IntHashSet>
}

internal class LayeredFlowRows(length: Int, reachableCount: (Int) -> Int) {
    private val outgoing = Array(length) { MutableIntObjectMap<IntArrayList>(initialCapacity = reachableCount(it)) }
    private val incoming = Array(length) { layer ->
        if (layer == 0) null else MutableIntObjectMap<IntArrayList>(initialCapacity = reachableCount(layer))
    }
    private val channelColumns = Array(length) { IntArrayList() }
    private val channelValues = Array(length) { LongArrayList() }
    val accepting = IntArrayList()

    fun arc(layer: Int, source: Int, target: Int, column: Int, value: Long) {
        val outMap = outgoing[layer]
        val outList = outMap[source] ?: IntArrayList().also { outMap.put(source, it) }
        outList.add(column)
        val nextLayer = layer + 1
        if (nextLayer < incoming.size) {
            val inMap = checkNotNull(incoming[nextLayer])
            val inList = inMap[target] ?: IntArrayList().also { inMap.put(target, it) }
            inList.add(column)
        }
        channelColumns[layer].add(column)
        channelValues[layer].add(value)
    }

    fun emit(builder: RelaxationBuilder, sequence: IntArray, reachable: Array<IntHashSet>, initial: Int): Boolean {
        val source = outgoing.getOrNull(0)?.get(initial) ?: return false
        if (source.isEmpty()) return false
        builder.row(source.toIntArray(), LongArray(source.size) { 1L }, LinearOp.EQ, 1L, Contribution.HULL)
        for (layer in 1 until sequence.size) {
            val outMap = outgoing[layer]
            val inMap = incoming[layer]
            reachable[layer].forEach { state ->
                val columns = IntArrayList()
                val values = LongArrayList()
                outMap[state]?.let {
                    for (k in 0 until it.size) {
                        columns.add(it[k])
                        values.add(1L)
                    }
                }
                inMap?.get(state)?.let {
                    for (k in 0 until it.size) {
                        columns.add(it[k])
                        values.add(-1L)
                    }
                }
                if (!columns.isEmpty()) {
                    builder.row(columns.toIntArray(), values.toLongArray(), LinearOp.EQ, 0L, Contribution.HULL)
                }
            }
        }
        if (accepting.isEmpty()) return false
        builder.row(accepting.toIntArray(), LongArray(accepting.size) { 1L }, LinearOp.EQ, 1L, Contribution.HULL)
        for (layer in sequence.indices) {
            if (channelColumns[layer].isEmpty()) return false
            builder.emitValueChannel(sequence[layer], channelColumns[layer], channelValues[layer])
        }
        return true
    }
}
