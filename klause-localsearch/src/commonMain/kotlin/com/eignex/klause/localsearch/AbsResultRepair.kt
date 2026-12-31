package com.eignex.klause.localsearch

internal class AbsResultRepair(private val state: LocalSearchState, private val sink: MoveSink) {
    fun propose(variable: Int, value: Long) {
        if (sink.absRepairDepth >= state.tuning.repairMaxDepth) return
        sink.absRepairDepth++
        try {
            propose(variable, value, 0)
        } finally {
            sink.absRepairDepth--
        }
    }

    private fun propose(variable: Int, value: Long, depth: Int) {
        if (depth >= state.tuning.repairMaxDepth || value < 0L || value !in state.rootDomains[variable] ||
            !sink.allowsDefinedInt(variable)
        ) return
        val definition = state.invariants?.intDefinition(variable) as? FunctionalObjective.Abs ?: return
        val input = definition.a.varId
        if (input < 0) return
        fun candidate(target: Long) {
            if (target !in state.rootDomains[input]) return
            if (state.invariants?.intDefinition(input) is FunctionalObjective.Abs) {
                propose(input, target, depth + 1)
            } else if (target != state.assignment.intValue(input)) {
                sink.addChannelingIntSet(state, input, target)
            }
        }
        candidate(value)
        if (value != 0L) candidate(-value)
    }
}
