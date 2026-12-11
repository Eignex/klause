package com.eignex.klause.propagation

internal class SelectorGrantTrace(private val emit: (String) -> Unit) {
    private val events = ArrayList<String>()
    private var grants = 0
    private var omitted = 0
    private var lastPoolVersion = 0L
    private var lastCutoff: Double? = null
    private var firstPublication = true
    private val rows = linkedMapOf<IntegerConflictRow, RowWork>()
    private val rowSnapshots = ArrayList<String>()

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
            captureRows("pre-first")
        }
        snapshot("publish $value $work", state)
    }

    fun fired(row: IntegerConflictRow, lane: String, initial: Boolean, useful: Boolean, work: Long) {
        val counters = rows.getOrPut(row, ::RowWork)
        counters.lane = lane
        when {
            initial -> counters.initial += work
            useful -> {
                counters.useful++
                counters.usefulWork += work
            }
            else -> {
                counters.idle++
                counters.idleWork += work
            }
        }
    }

    fun settle(work: Long, state: PropagationState) {
        if (grants != 1) return
        state.selectorGrantTrace = null
        captureRows("first-grant")
        snapshot("settle $work", state)
    }

    private fun captureRows(phase: String) {
        for ((ordinal, entry) in rows.entries.withIndex()) {
            val (row, counters) = entry
            rowSnapshots.add("row-work $phase $ordinal ${row.directionHash} ${row.bound} ${row.guard} ${row.variables.size} " +
                "${counters.lane} ${counters.initial} ${counters.useful} ${counters.usefulWork} " +
                "${counters.idle} ${counters.idleWork}")
        }
    }

    private class RowWork {
        var lane = ""
        var initial = 0L
        var useful = 0L
        var usefulWork = 0L
        var idle = 0L
        var idleWork = 0L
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
        rowSnapshots.forEach(emit)
        events.clear()
        rowSnapshots.clear()
        rows.clear()
    }
}
