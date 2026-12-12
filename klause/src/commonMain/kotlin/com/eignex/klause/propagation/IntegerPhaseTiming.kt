package com.eignex.klause.propagation

import kotlin.time.TimeSource

internal class IntegerPhaseTiming {
    enum class Phase {
        RowNoOp,
        RowDeduction,
        RowConflict,
        RowInterrupted,
        RowReason,
        RowConflictReason,
        Analysis,
        Discovery,
        Qualification,
        RoundReduction,
        RoundLookup,
        RoundStore,
        DecisionAssertion,
        NodePolicy,
        Reduction,
        DuplicateCheck,
        AssertionCheck,
    }

    private val nanos = LongArray(Phase.entries.size)
    private val calls = LongArray(Phase.entries.size)
    var insideRow = false
    var terminalJournal = false
    private val terminalBranches = ArrayList<String>()
    private var omittedBranches = 0

    fun branch(kind: String, state: PropagationState, decisions: Long, level: Int, decision: String) {
        if (terminalBranches.size == 2048) {
            omittedBranches++
            return
        }
        terminalBranches.add("$kind|${state.work}|${state.workLimit}|$decisions|$level|${state.undo.size}|$decision")
    }

    fun emitTerminalBranches(session: Int) {
        if (!terminalJournal) return
        println("c integer-terminal-journal $session ${terminalBranches.size} $omittedBranches")
        terminalBranches.forEach { println("c integer-terminal-branch $session $it") }
        terminalBranches.clear()
        omittedBranches = 0
        terminalJournal = false
    }

    fun nanos(phase: Phase): Long = nanos[phase.ordinal]

    fun retainedNanos(): Long = nanos(Phase.RowNoOp) + nanos(Phase.RowDeduction) +
        nanos(Phase.RowConflict) + nanos(Phase.RowInterrupted)

    fun record(phase: Phase, start: TimeSource.Monotonic.ValueTimeMark) {
        val index = phase.ordinal
        nanos[index] += start.elapsedNow().inWholeNanoseconds
        calls[index]++
    }

    fun snapshot(): Map<String, Long> = buildMap {
        for (phase in Phase.entries) {
            put("learningIntegerTimed${phase.name}Nanos", nanos[phase.ordinal])
            put("learningIntegerTimed${phase.name}Calls", calls[phase.ordinal])
        }
    }
}

internal inline fun <T> IntegerPhaseTiming?.measure(phase: IntegerPhaseTiming.Phase, action: () -> T): T {
    if (this == null) return action()
    val start = TimeSource.Monotonic.markNow()
    try {
        return action()
    } finally {
        record(phase, start)
    }
}

internal inline fun <T> PropagationState.timeRetainedRowReason(action: () -> T): T =
    integerPhaseTiming?.takeIf { it.insideRow }.measure(IntegerPhaseTiming.Phase.RowReason, action)
