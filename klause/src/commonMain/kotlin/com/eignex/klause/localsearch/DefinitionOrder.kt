package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

@Suppress("CyclomaticComplexMethod", "LongMethod")
internal fun orderedDefinitions(
    problem: Problem,
    nodes: List<SweepNode>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<SweepNode> {
    var visits = 0
    fun stopped(): Boolean = visits++ % INITIALIZATION_BATCH == 0 && cancellation()
    val intOutputs = DefinitionOutputSlots(problem.numIntVars.toLong(), nodes.size)
    val boolOutputs = DefinitionOutputSlots(problem.numBoolVars.toLong(), nodes.size)
    for (i in nodes.indices) {
        if (stopped()) return emptyList()
        val node = nodes[i]
        val count = if (node.outIsBool) problem.numBoolVars else problem.numIntVars
        if (node.out !in 0 until count || node.intInputs.any { it !in 0 until problem.numIntVars }) return emptyList()
        node.forEachBooleanInput { if (it !in 0 until problem.numBoolVars) return emptyList() }
        val outputs = if (node.outIsBool) boolOutputs else intOutputs
        outputs[node.out] = if (outputs[node.out] != -1) -2 else i
    }
    val pending = IntArray(nodes.size)
    val followers = arrayOfNulls<IntArrayList>(nodes.size)
    val ready = IntArrayDeque()
    for (i in nodes.indices) {
        if (stopped()) return emptyList()
        val node = nodes[i]
        if ((if (node.outIsBool) boolOutputs else intOutputs)[node.out] != i) continue
        for (input in node.intInputs) {
            if (stopped()) return emptyList()
            val parent = intOutputs[input]
            if (parent >= 0) {
                pending[i]++
                val children = followers[parent] ?: IntArrayList().also { followers[parent] = it }
                children.add(i)
            }
        }
        node.forEachBooleanInput { input ->
            if (stopped()) return emptyList()
            val parent = boolOutputs[input]
            if (parent >= 0) {
                pending[i]++
                val children = followers[parent] ?: IntArrayList().also { followers[parent] = it }
                children.add(i)
            }
        }
        if (pending[i] == 0) ready.addLast(i)
    }
    val ordered = ArrayList<SweepNode>(nodes.size)
    while (ready.isNotEmpty()) {
        if (stopped()) return emptyList()
        val i = ready.removeFirst()
        ordered.add(nodes[i])
        val children = followers[i] ?: continue
        for (k in 0 until children.size) {
            if (stopped()) return emptyList()
            val child = children[k]
            if (--pending[child] == 0) ready.addLast(child)
        }
    }
    return if (cancellation()) emptyList() else ordered
}

internal class DefinitionOutputSlots(coordinates: Long, candidates: Int) {
    private val dense =
        if (coordinates in 0L..minOf(Int.MAX_VALUE.toLong(), 2L * candidates)) IntArray(coordinates.toInt()) { -1 }
        else null
    private val sparse = if (dense == null) MutableIntIntMap() else null

    operator fun get(coordinate: Int): Int {
        val slots = dense ?: return checkNotNull(sparse).getOrDefault(coordinate, -1)
        return slots.getOrElse(coordinate) { -1 }
    }

    operator fun set(coordinate: Int, index: Int) {
        if (dense != null) dense[coordinate] = index else checkNotNull(sparse).put(coordinate, index)
    }
}

internal inline fun <T> definitionOutputSlots(
    nodes: List<T>,
    output: (T) -> Int?,
): DefinitionOutputSlots {
    var columns = 0L
    var count = 0
    for (node in nodes) {
        val coordinate = output(node) ?: continue
        if (coordinate < 0) return DefinitionOutputSlots(-1, 0)
        columns = maxOf(columns, coordinate.toLong() + 1)
        count++
    }
    return DefinitionOutputSlots(columns, count)
}

internal fun ExecutionControl.definitionStopped(): Boolean {
    if (this()) return true
    charge(1)
    return this()
}
