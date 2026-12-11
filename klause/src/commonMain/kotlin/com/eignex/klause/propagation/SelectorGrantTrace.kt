package com.eignex.klause.propagation

import kotlin.time.TimeSource

internal enum class AssertionPhase { Total, Domains, NarrowActivity, NarrowEndpoints, WideActivity, WideEndpoints }

internal inline fun <T> SelectorGrantTrace?.measureAssertion(
    phase: AssertionPhase,
    state: PropagationState,
    block: () -> T,
): T {
    if (this == null) return block()
    val work = state.work
    val started = TimeSource.Monotonic.markNow()
    try {
        return block()
    } finally {
        assertionPhase(phase, state.work - work, started.elapsedNow().inWholeNanoseconds)
    }
}

internal class SelectorGrantTrace(private val emit: (String) -> Unit) {
    private val events = ArrayList<String>()
    private var grants = 0
    private var omitted = 0
    private var lastPoolVersion = 0L
    private var lastCutoff: Double? = null
    private var firstPublication = true
    private var assertions = 0L
    private val assertionCounts = LongArray(AssertionPhase.entries.size)
    private val assertionWork = LongArray(assertionCounts.size)
    private val assertionNanos = LongArray(assertionCounts.size)

    fun open(work: Long, offered: Long, state: PropagationState) {
        grants++
        if (grants != 1) return
        state.selectorGrantTrace = this
        record("open $work $offered ${state.currentLevel} ${state.work}")
    }

    fun pooled(version: Long, value: Double) {
        if (grants != 1 || lastPoolVersion == version) return
        lastPoolVersion = version
        record("pool $version $value")
    }

    fun cutoff(value: Double) {
        if (grants != 1 || lastCutoff == value) return
        lastCutoff = value
        record("cutoff $value")
    }

    fun admitted(row: IntegerConflictRow, state: PropagationState) {
        record("admit ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard}")
    }

    fun used(row: IntegerConflictRow, state: PropagationState, deductions: Long, consistent: Boolean) {
        record("use ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard} " +
            "$deductions $consistent")
    }

    fun publication(value: Double, work: Long, state: PropagationState) {
        if (grants != 1) return
        if (firstPublication) {
            firstPublication = false
            captureAssertions("pre-first")
        }
        snapshot("publish $value $work", state)
    }

    fun settle(work: Long, state: PropagationState) {
        if (grants != 1) return
        state.selectorGrantTrace = null
        captureAssertions("first-grant")
        snapshot("settle $work", state)
    }

    fun assertionResult(asserts: Boolean) {
        if (asserts) assertions++
    }

    fun assertionPhase(phase: AssertionPhase, work: Long, nanos: Long) {
        val index = phase.ordinal
        assertionCounts[index]++
        assertionWork[index] += work
        assertionNanos[index] += nanos
    }

    private fun captureAssertions(window: String) {
        for (phase in AssertionPhase.entries) {
            val index = phase.ordinal
            record("historical-assertion $window ${phase.name} ${assertionCounts[index]} " +
                "${assertionWork[index]} ${assertionNanos[index]} $assertions")
        }
    }

    private fun snapshot(event: String, state: PropagationState) {
        record("$event ${state.work} ${state.integerRowsDerived} ${state.integerRowAnalysisWork} " +
            "${state.integerRowAttachmentWork} ${state.integerRowPropagationWork} " +
            "${state.integerRowPostInitialUsefulFires} ${state.integerRowRetainedSeedUses} " +
            "${state.integerRowRetainedEndpointUses}")
    }

    private fun record(event: String) {
        if (events.size < 1024) events.add(event) else omitted++
    }

    fun flush() {
        emit("end $grants $omitted")
        events.forEach(emit)
        events.clear()
    }
}
