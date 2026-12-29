package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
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
    fun follow(parent: Int, node: Int) {
        if (parent < 0) return
        pending[node]++
        val children = followers[parent] ?: IntArrayList().also { followers[parent] = it }
        children.add(node)
    }
    for (i in nodes.indices) {
        if (stopped()) return emptyList()
        val node = nodes[i]
        if ((if (node.outIsBool) boolOutputs else intOutputs)[node.out] != i) continue
        for (input in node.intInputs) {
            if (stopped()) return emptyList()
            follow(intOutputs[input], i)
        }
        node.forEachBooleanInput { input ->
            if (stopped()) return emptyList()
            follow(boolOutputs[input], i)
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

internal class DefinitionOutputSlots(coordinates: Long, candidates: Int, private val first: Int = 0) {
    private val dense =
        if (coordinates in 0L..minOf(Int.MAX_VALUE.toLong(), 2L * candidates)) IntArray(coordinates.toInt()) { -1 }
        else null
    private val sparse = if (dense == null) MutableIntIntMap() else null

    operator fun get(coordinate: Int): Int {
        val slots = dense ?: return checkNotNull(sparse).getOrDefault(coordinate, -1)
        val offset = coordinate.toLong() - first
        return if (offset >= 0L && offset < slots.size) slots[offset.toInt()] else -1
    }

    operator fun set(coordinate: Int, index: Int) {
        if (dense != null) dense[(coordinate.toLong() - first).toInt()] = index
        else checkNotNull(sparse).put(coordinate, index)
    }
}

internal class DefinitionOutputRange {
    var first = Int.MAX_VALUE
        private set
    private var last = Int.MIN_VALUE
    var count = 0
        private set

    val width: Long get() = if (count == 0) 0 else last.toLong() - first + 1

    fun include(output: Int) {
        first = minOf(first, output)
        last = maxOf(last, output)
        count++
    }

    fun slots(): DefinitionOutputSlots = DefinitionOutputSlots(width, count, first)
}

// The slot of each output holds the index of its last writer.
internal inline fun <T> definitionOutputSlots(
    nodes: List<T>,
    output: (T) -> Int?,
): DefinitionOutputSlots {
    val range = DefinitionOutputRange()
    for (node in nodes) output(node)?.let(range::include)
    val slots = range.slots()
    for (i in nodes.indices) output(nodes[i])?.let { slots[it] = i }
    return slots
}

internal fun ExecutionControl.definitionStopped(): Boolean = this() || stoppedAfter()

internal fun ExecutionControl.emptyDefinitionScans(visits: Long): Boolean {
    val source = admission?.takeIf { it.metered }
    if (source == null && accounting == null) return this()
    var remaining = visits
    while (remaining > 0) {
        if (source == null) {
            // An opaque meter can stop on any debit.
            if (definitionStopped()) return true
            remaining--
        } else {
            if (this() || source.exhausted) return true
            // A sibling may temporarily hold the last grant. Only settled work exhausts the quota.
            val grant = source.reserve(minOf(remaining, Int.MAX_VALUE.toLong()).toInt()) ?: continue
            grant.settle(grant.capacity)
            remaining -= grant.capacity
        }
    }
    return this() || source?.exhausted == true
}

// The hinted columns as flags, or null when stopped. A hint past the last column names none.
internal fun hintedColumns(hints: IntArray, numIntVars: Int, cancellation: ExecutionControl): BooleanArray? {
    val hinted = BooleanArray(numIntVars)
    for (v in hints) {
        if (cancellation.definitionStopped()) return null
        if (v in hinted.indices) hinted[v] = true
    }
    return hinted
}
