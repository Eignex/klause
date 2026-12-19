package com.eignex.klause.localsearch

internal class ElementResultRepair(
    private val state: LocalSearchState,
    private val sink: MoveSink,
    private val definition: ElementResultDefinition,
) {
    fun propose(value: Long, depth: Int = 0): Int {
        val out = definition.out
        val arrSize = definition.arrSize
        if (depth >= MAX_DEPTH || arrSize == 0 || !sink.allowsDefinedInt(out) || value !in state.rootDomains[out]) {
            return 0
        }
        var added = 0
        val idx = definition.idx
        val indexOffset = definition.indexOffset
        val arrIsVars = definition.arrIsVars
        val index = state.assignment.intValue(idx)
        if (arrIsVars && index >= indexOffset && index < indexOffset.toLong() + arrSize) {
            val selected = definition.entryAt((index - indexOffset).toInt()).toInt()
            if (value in state.rootDomains[selected] && value != state.assignment.intValue(selected)) {
                val nested = state.invariants?.elementResultDefinition(selected)
                if (nested != null) {
                    added += ElementResultRepair(state, sink, nested).propose(value, depth + 1)
                } else {
                    val before = sink.size
                    sink.addChannelingIntSet(state, selected, value)
                    added += sink.size - before
                }
            }
        }
        if (added >= MAX_ALTERNATIVES) return added
        val offset = state.rng.nextInt(arrSize)
        for (i in 0 until minOf(arrSize, MAX_POSITIONS)) {
            val position = ((offset.toLong() + i) % arrSize).toInt()
            val entry = definition.entryAt(position)
            val current = if (arrIsVars) state.assignment.intValue(entry.toInt()) else entry
            val target = indexOffset.toLong() + position
            if (current != value || target == index || target !in state.rootDomains[idx]) continue
            val before = sink.size
            sink.addElementIndexSet(state, idx, target)
            added += sink.size - before
            if (added >= MAX_ALTERNATIVES) break
        }
        return added
    }

    private companion object {
        const val MAX_ALTERNATIVES = 4
        const val MAX_POSITIONS = 32
        const val MAX_DEPTH = 16
    }
}
