package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef

internal class LpDepthTransitionTrace {
    enum class Event {
        SLICE, SLICE_END, CUTOFF, RESET_MODEL, RESET_ROWS, RESET_CONSTANT, RESET_CUTOFF,
        RESET_MAPPING, RESET_KIND, RESET_MISSING, RESET, RESTART, POINT, NUMERIC, OUTCOME,
        FORMATION, BRANCH, LOOKUP, REPLAY_DOWN, REPLAY_UP, REPLAY_DOWN_OUTCOME, REPLAY_UP_OUTCOME,
        PROPOSAL, COMMIT, ACCEPT, ACCEPT_CHANGED,
    }

    private val records = LongArray(LIMIT * WIDTH)
    private var size = 0
    private var omitted = 0L

    fun record(event: Event, node: Long, scope: Long, depth: Int, a: Long = 0, b: Long = 0,
        c: Long = 0, d: Long = 0, e: Long = 0,
    ) {
        if (size == LIMIT) {
            omitted++
            return
        }
        val index = size++ * WIDTH
        records[index] = event.ordinal.toLong()
        records[index + 1] = node
        records[index + 2] = scope
        records[index + 3] = depth.toLong()
        records[index + 4] = a
        records[index + 5] = b
        records[index + 6] = c
        records[index + 7] = d
        records[index + 8] = e
    }

    fun render(): String = buildString {
        append("BEGIN rows=").append(size).append(" omitted=").append(omitted)
        for (row in 0 until size) {
            val index = row * WIDTH
            append('\n').append(Event.entries[records[index].toInt()].name)
            for (column in 1 until WIDTH) append('\t').append(records[index + column])
        }
        append("\nEND")
    }

    companion object {
        private const val WIDTH = 9
        private const val LIMIT = 24_576

        fun key(variable: VarRef): Long = variable.varId.toLong() * 2L + if (variable is VarRef.Bool) 1L else 0L

        fun decisionKind(decision: SearchDecision?): Long = when (decision) {
            is SearchDecision.Bool -> if (decision.literal and 1 == 0) 1 else -1
            is SearchDecision.IntAtMost -> -2
            is SearchDecision.IntAtLeast -> 2
            is SearchDecision.IntEqual -> 3
            else -> 0
        }

        fun decisionValue(decision: SearchDecision?): Long = when (decision) {
            is SearchDecision.Bool -> (decision.literal ushr 1).toLong()
            is SearchDecision.IntAtMost -> decision.upper
            is SearchDecision.IntAtLeast -> decision.lower
            is SearchDecision.IntEqual -> decision.value
            else -> 0
        }
    }
}
